import Canon.Lemmas.ComplementaryLemmas.ClaspedBasis.TemperleyLieb

/-!
# Composites of webs on two strands

The composite of two given crossingless matchings of the Temperley–Lieb spider, with the number of
its loops, by a function that can be evaluated; and its values on two strands.
-/

open Spider Spider.CrossinglessMatching

namespace ComplementaryLemmas.ClaspedBasis

/-- Stitching `k` pairs of points of a matching: the number of loops and the matching left. -/
def stitched : (k p : ℕ) → CrossinglessMatching (k + k + p) → ℕ × CrossinglessMatching p
  | 0, _, m => (0, m.cast (by omega))
  | k + 1, p, m =>
    let m' := rotate^[k + k + p + 2 - k] (m.cast (by omega : _ = k + k + p + 2))
    let r := stitched k p (rotate^[k] m'.capMatching)
    ((if m'.partner 0 = 1 then 1 else 0) + r.1, r.2)

/-- The composite of two matchings: the number of loops and the matching left. -/
def composed {a b c : FreeMonoid Unit} (x : CrossinglessMatching (a * b).length)
    (y : CrossinglessMatching (star b * c).length) : ℕ × CrossinglessMatching (a * c).length :=
  let r := stitched b.length (c * a).length ((rotate^[(b * star b * c).length] ((x.join y).cast
    (by simp only [FreeMonoid.length_mul, length_star, add_assoc] :
      _ = (a * (b * star b * c)).length))).cast
    (by simp only [FreeMonoid.length_mul, length_star]; omega))
  (r.1, (rotate^[a.length] r.2).cast (by simp only [FreeMonoid.length_mul, add_comm]))

variable {R : Type*} [CommRing R] (δ : R)

/-- The stitch of a basis web. -/
theorem stitchLin_single (k p : ℕ) (m : CrossinglessMatching (k + k + p)) :
    stitchLin R δ k p (Finsupp.single m 1) =
      δ ^ (stitched k p m).1 • Finsupp.single (stitched k p m).2 1 := by
  induction k with
  | zero =>
    rw [stitchLin, castLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, stitched, pow_zero,
      one_smul]
  | succ k ih =>
    rw [stitchLin, LinearMap.comp_apply, LinearMap.comp_apply, castLin, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, capAt, LinearMap.comp_apply, LinearMap.comp_apply,
      rotateLin_single, capFront, Finsupp.linearCombination_single, one_smul, map_smul,
      rotateLin_single, map_smul, ih, smul_smul, stitched, pow_add]
    congr 2
    split_ifs <;> simp

/-- The composite of two basis webs. -/
theorem compose_single {a b c : FreeMonoid Unit} (x : CrossinglessMatching (a * b).length)
    (y : CrossinglessMatching (star b * c).length) :
    (a1Spider R δ).compose (Finsupp.single x 1 : WebSpace R _)
        (Finsupp.single y 1 : WebSpace R _) =
      (δ ^ (composed x y).1 • Finsupp.single (composed x y).2 1 : WebSpace R _) := by
  simp only [LinearSpiderData.compose, SpiderData.midStitch, LinearSpiderData.toSpiderData]
  erw [join_single, cast_single _ (by simp only [mul_assoc])]
  simp only [rotate_single]
  erw [cast_single _ (by simp only [mul_assoc])]
  have hst (m : CrossinglessMatching (b * star b * (c * a)).length) :
      (a1Spider R δ).stitch b (c * a) (Finsupp.single m 1) =
        stitchLin R δ b.length (c * a).length (Finsupp.single (m.cast (by
          simp only [FreeMonoid.length_mul, length_star])) 1) := by
    show stitchLin R δ _ _ (castLin R _ (Finsupp.single m 1)) = _
    rw [castLin, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  erw [hst, stitchLin_single, map_smul, rotate_single]
  simp only [cast_cast']
  rfl

/-! ### Two strands -/

/-- Two strands. -/
abbrev two : FreeMonoid Unit := .ofList [(), ()]

/-- The matching of two points. -/
def arc : CrossinglessMatching 2 := rainbow 1

/-- Two strands from the bottom to the top. -/
def through : CrossinglessMatching 4 := rainbow 2

/-- A cup below a cap. -/
def turnback : CrossinglessMatching 4 :=
  ⟨![1, 0, 3, 2], by intro i; fin_cases i <;> rfl, by decide, by decide⟩

/-- A web with two ends is a multiple of an arc. -/
theorem exists_eq_smul_arc (x : WebSpace R 2) : ∃ a : R, x = a • Finsupp.single arc 1 := by
  refine ⟨x arc, Finsupp.ext fun m => ?_⟩
  obtain rfl : m = arc := CrossinglessMatching.ext (funext fun i => by
    have (a i : Fin 2) : a ≠ i → a = arc.partner i := by revert a i; decide +kernel
    exact this _ _ (m.ne_self i))
  rw [Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- There are no webs with three ends. -/
theorem eq_zero_of_three (x : WebSpace R 3) : x = 0 := by
  ext m
  have (f : Fin 3 → Fin 3) (h : ∀ i, f (f i) = i) : ∃ i, f i = i := by
    revert f
    decide +kernel
  obtain ⟨i, hi⟩ := this _ m.involutive
  exact (m.ne_self i hi).elim

/-- An arc below an arc. -/
theorem compose_arc_arc : (a1Spider R δ).compose (a := two) (b := 1) (c := two)
    (Finsupp.single arc 1 : WebSpace R 2) (Finsupp.single arc 1 : WebSpace R 2) =
      (Finsupp.single turnback 1 : WebSpace R 4) := by
  refine (compose_single δ (a := two) (b := 1) (c := two) arc arc).trans ?_
  have h : composed (a := two) (b := 1) (c := two) arc arc = (0, turnback) :=
    Prod.ext (by decide +kernel) (CrossinglessMatching.ext (funext (by decide +kernel)))
  rw [h, pow_zero]
  exact one_smul R _

/-- A combination of the webs on two strands, with an arc above. -/
theorem compose_arc (r : R) : (a1Spider R δ).compose (a := two) (b := two) (c := 1)
    (Finsupp.single through 1 + r • Finsupp.single turnback 1 : WebSpace R 4)
    (Finsupp.single arc 1 : WebSpace R 2) =
      ((1 + r * δ) • Finsupp.single arc 1 : WebSpace R 2) := by
  obtain ⟨f, hf⟩ := exists_linearMap_compose (a1Spider R δ) two two 1
  have h₁ := (hf _ _).symm.trans (compose_single δ (a := two) (b := two) (c := 1) through arc)
  have h₂ := (hf _ _).symm.trans (compose_single δ (a := two) (b := two) (c := 1) turnback arc)
  have h : composed (a := two) (b := two) (c := 1) through arc = (0, arc) :=
    Prod.ext (by decide +kernel) (CrossinglessMatching.ext (funext (by decide +kernel)))
  have h' : composed (a := two) (b := two) (c := 1) turnback arc = (1, arc) :=
    Prod.ext (by decide +kernel) (CrossinglessMatching.ext (funext (by decide +kernel)))
  rw [h] at h₁
  rw [h'] at h₂
  have (s : WebSpace R 2) : δ ^ 0 • s + r • δ ^ 1 • s = (1 + r * δ) • s := by module
  exact (hf _ _).trans ((f.map_add₂ _ _ _).trans ((congrArg₂ (· + ·) h₁
    ((f.map_smul₂ r _ _).trans (congrArg (r • ·) h₂))).trans (this _)))

/-- A combination of the webs on two strands, composed with itself. -/
theorem compose_self_of_two {r : R} (hr : 1 + r * δ = 0) :
    (a1Spider R δ).compose (a := two) (b := two) (c := two)
      (Finsupp.single through 1 + r • Finsupp.single turnback 1 : WebSpace R 4)
      (Finsupp.single through 1 + r • Finsupp.single turnback 1 : WebSpace R 4) =
        (Finsupp.single through 1 + r • Finsupp.single turnback 1 : WebSpace R 4) := by
  obtain ⟨f, hf⟩ := exists_linearMap_compose (a1Spider R δ) two two two
  have key (x y : CrossinglessMatching 4) := (hf _ _).symm.trans
    (compose_single δ (a := two) (b := two) (c := two) x y)
  have h₁ := key through through
  have h₂ := key through turnback
  have h₃ := key turnback through
  have h₄ := key turnback turnback
  rw [show composed (a := two) (b := two) (c := two) through through = (0, through) from
    Prod.ext (by decide +kernel) (CrossinglessMatching.ext (funext (by decide +kernel)))] at h₁
  rw [show composed (a := two) (b := two) (c := two) through turnback = (0, turnback) from
    Prod.ext (by decide +kernel) (CrossinglessMatching.ext (funext (by decide +kernel)))] at h₂
  rw [show composed (a := two) (b := two) (c := two) turnback through = (0, turnback) from
    Prod.ext (by decide +kernel) (CrossinglessMatching.ext (funext (by decide +kernel)))] at h₃
  rw [show composed (a := two) (b := two) (c := two) turnback turnback = (1, turnback) from
    Prod.ext (by decide +kernel) (CrossinglessMatching.ext (funext (by decide +kernel)))] at h₄
  have (s t : WebSpace R 4) : δ ^ 0 • s + r • δ ^ 0 • t + r • (δ ^ 0 • t + r • δ ^ 1 • t) =
      s + r • t := by
    have : δ ^ 0 • s + r • δ ^ 0 • t + r • (δ ^ 0 • t + r • δ ^ 1 • t) =
      s + r • t + r • (1 + r * δ) • t := by module
    rw [this, hr, zero_smul, smul_zero, add_zero]
  have add (x : CrossinglessMatching 4) {v v' : WebSpace R 4}
      (h : f (Finsupp.single through 1 : WebSpace R 4) (Finsupp.single x 1 : WebSpace R 4) = v)
      (h' : f (Finsupp.single turnback 1 : WebSpace R 4) (Finsupp.single x 1 : WebSpace R 4) = v') :
      f (Finsupp.single through 1 + r • Finsupp.single turnback 1 : WebSpace R 4)
        (Finsupp.single x 1 : WebSpace R 4) = v + r • v' :=
    (f.map_add₂ _ _ _).trans
      (congrArg₂ (· + ·) h ((f.map_smul₂ r _ _).trans (congrArg (r • ·) h')))
  exact (hf _ _).trans (((f _).map_add _ _).trans ((congrArg₂ (· + ·) (add _ h₁ h₃)
    (((f _).map_smul r _).trans (congrArg (r • ·) (add _ h₂ h₄)))).trans (this _ _)))

/-- A web on two strands that factors through fewer is a multiple of a cup below a cap. -/
theorem exists_compose_eq_smul {t : FreeMonoid Unit} (ht : t.length < 2)
    (y : (a1Spider R δ).W (two * t)) (z : (a1Spider R δ).W (star t * two)) :
    ∃ r : R, (a1Spider R δ).compose y z = (r • Finsupp.single turnback 1 : WebSpace R 4) := by
  obtain ⟨f, hf⟩ := exists_linearMap_compose (a1Spider R δ) two t two
  rw [hf]
  match t, ht with
  | .ofList [], _ =>
    obtain ⟨a, rfl⟩ := exists_eq_smul_arc (R := R) y
    obtain ⟨b, rfl⟩ := exists_eq_smul_arc (R := R) z
    have h := (hf _ _).symm.trans (compose_arc_arc δ)
    exact ⟨a * b, (f.map_smul₂ a _ _).trans ((congrArg (a • ·) (((f _).map_smul b _).trans
      (congrArg (b • ·) h))).trans (smul_smul a b _))⟩
  | .ofList [()], _ =>
    rw [show y = 0 from eq_zero_of_three (R := R) y, map_zero]
    exact ⟨0, (zero_smul R _).symm⟩

end ComplementaryLemmas.ClaspedBasis
