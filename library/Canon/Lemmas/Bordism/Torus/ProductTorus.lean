/-
Structures on a product of spheres times a vector space, extended to a product with a torus.
-/
import Canon.Lemmas.Bordism.Torus.ProductAngle
import Canon.Lemmas.Bordism.Torus.ProductComap
import Canon.Lemmas.Bordism.Torus.ProductSpheres

/-!
# Extending a structure from a disc to a torus

For a product `Q` of spheres the product `Q × T^m × ℝ` is again a product of spheres times a line.
The angle chart gives a globally smooth map `torusProj` from it to `Q × ℝ^m × ℝ` and a smooth
family of linear maps `torusSpeed` that trivialises its tangent spaces, equal to the derivative
of `torusProj` below height `1`.  A structure on `Q × ℝ^m × ℝ` pulls back along them to one on
`Q × T^m × ℝ`, and `torusLift` inverts the map below height `1`.

## Main definitions

* `HigherBord.Torus.torusExtension`: the structure on the product with the torus.

## Main results

* `HigherBord.Torus.torusLift_torusProj`, `HigherBord.Torus.torusProj_torusLift`.
* `HigherBord.Torus.fderiv_torusProj`: below height `1` the trivialisation is the derivative.
-/

noncomputable section

open Bundle Set Function
open scoped ContDiff

namespace HigherBord.Torus

variable {ι : Type} [Fintype ι] {m : ℕ} (a : ι → ℕ)

/-- The ambient space of the product of the spheres, `ℝ^m` and the line. -/
abbrev DiscSpace (m : ℕ) : Type := ((i : ι) → Fin (a i + 1) → ℝ) × (Fin m → ℝ) × ℝ

/-- The dimensions of the factors of the product with the torus. -/
abbrev withCircles (m : ℕ) : ι ⊕ Fin m → ℕ := Sum.elim a fun _ => 1

/-- The ambient space of the product of the spheres, the torus and the line. -/
abbrev TorusSpace (m : ℕ) : Type :=
  ((i : ι ⊕ Fin m) → Fin (withCircles a m i + 1) → ℝ) × ℝ

variable {a}

/-- The restriction to the spheres, as a continuous linear map. -/
def spherePart : TorusSpace a m →L[ℝ] ((i : ι) → Fin (a i + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun j : ι ⊕ Fin m => Fin (withCircles a m j + 1) → ℝ) (Sum.inl i)).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)

/-- A circle factor, as a point of the plane. -/
def circlePart (i : Fin m) : TorusSpace a m →L[ℝ] ℝ × ℝ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).prod
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)).comp
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun j : ι ⊕ Fin m => Fin (withCircles a m j + 1) → ℝ) (Sum.inr i)).comp
        (ContinuousLinearMap.fst ℝ _ ℝ))

/-- The height on the torus factor. -/
def torusLevel (x : TorusSpace a m) : ℝ := torusHeight fun i => circlePart i x

/-- The angle chart on the torus factor. -/
def torusProj (x : TorusSpace a m) : DiscSpace a m :=
  (spherePart x, fun i => circleChart (circlePart i x), x.2)

/-- The trivialisation of the tangent spaces. -/
def torusSpeed (x : TorusSpace a m) : TorusSpace a m →L[ℝ] DiscSpace a m :=
  spherePart.prod ((ContinuousLinearMap.pi fun i => (circleSpeed (circlePart i x)).comp
    (circlePart i)).prod (ContinuousLinearMap.snd ℝ _ ℝ))

/-- The point of the product with the torus with given disc coordinates. -/
def torusLift (z : DiscSpace a m) : TorusSpace a m :=
  (fun j => Sum.rec (motive := fun j => Fin (withCircles a m j + 1) → ℝ) z.1
    (fun i => ![(circleParam (z.2.1 i)).1, (circleParam (z.2.1 i)).2]) j, z.2.2)

/-- The height on the torus factor is smooth. -/
theorem contDiff_torusLevel : ContDiff ℝ ∞ (torusLevel (a := a) (m := m)) :=
  contDiff_torusHeight.comp (contDiff_pi.2 fun i => (circlePart (a := a) i).contDiff (𝕜 := ℝ))

/-- The projection is smooth. -/
theorem contDiff_torusProj : ContDiff ℝ ∞ (torusProj (a := a) (m := m)) :=
  ((spherePart (a := a) (m := m)).contDiff (𝕜 := ℝ)).prodMk ((contDiff_pi.2 fun i =>
    contDiff_circleChart.comp ((circlePart (a := a) i).contDiff (𝕜 := ℝ))).prodMk contDiff_snd)

/-- The trivialisation is continuous. -/
theorem continuous_torusSpeed : Continuous (torusSpeed (a := a) (m := m)) := by
  refine continuous_clm_apply.2 fun u => ?_
  exact continuous_const.prodMk ((continuous_pi fun i =>
    ((contDiff_circleSpeed.continuous.comp (circlePart i).continuous).clm_apply
      continuous_const)).prodMk continuous_const)

/-- The lift is smooth. -/
theorem contDiff_torusLift : ContDiff ℝ ∞ (torusLift (a := a) (m := m)) := by
  refine (contDiff_pi.2 fun j => ?_).prodMk (contDiff_snd.comp contDiff_snd)
  rcases j with i | i
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : ι => Fin (a i + 1) → ℝ) i).comp
      (ContinuousLinearMap.fst ℝ _ ((Fin m → ℝ) × ℝ))).contDiff (𝕜 := ℝ)
  · have h : ContDiff ℝ ∞ fun z : DiscSpace a m => circleParam (z.2.1 i) :=
      contDiff_circleParam.comp ((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd))
    refine contDiff_pi.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · exact h.fst
    · exact h.snd

variable {x : TorusSpace a m}

omit [Fintype ι] in
/-- A circle factor of a point of the product lies on the circle. -/
theorem circlePart_mem (hx : x.1 ∈ sphereProd (withCircles a m)) (i : Fin m) :
    (circlePart i x).1 ^ 2 + (circlePart i x).2 ^ 2 = 1 := by
  have h : ∑ j : Fin 2, x.1 (Sum.inr i) j ^ 2 = 1 := hx (Sum.inr i)
  rwa [Fin.sum_univ_two] at h

omit [Fintype ι] in
/-- The projection lands in the product of the spheres and the vector space. -/
theorem torusProj_mem (hx : x.1 ∈ sphereProd (withCircles a m)) :
    (torusProj x).1 ∈ sphereProd a :=
  fun i => hx (Sum.inl i)

/-- A tangent vector of a circle factor. -/
theorem circlePart_tangent {u : TorusSpace a m} (hx : x.1 ∈ sphereProd (withCircles a m))
    (hu : u ∈ tangentSpace (sphereProd (withCircles a m) ×ˢ (univ : Set ℝ)) x) (i : Fin m) :
    (circlePart i x).1 * (circlePart i u).1 + (circlePart i x).2 * (circlePart i u).2 = 0 := by
  have h : ∑ j : Fin 2, x.1 (Sum.inr i) j * u.1 (Sum.inr i) j = 0 :=
    (mem_tangentSpace_sphereProd hx).1 hu (Sum.inr i)
  rwa [Fin.sum_univ_two] at h

/-- The trivialisation maps tangent vectors to tangent vectors. -/
theorem torusSpeed_mem (hx : x.1 ∈ sphereProd (withCircles a m)) {u : TorusSpace a m}
    (hu : u ∈ tangentSpace (sphereProd (withCircles a m) ×ˢ (univ : Set ℝ)) x) :
    torusSpeed x u ∈
      tangentSpace (sphereProd a ×ˢ (univ : Set ((Fin m → ℝ) × ℝ))) (torusProj x) :=
  (mem_tangentSpace_sphereProd (W := (Fin m → ℝ) × ℝ) (torusProj_mem hx)).2 fun i =>
    (mem_tangentSpace_sphereProd hx).1 hu (Sum.inl i)

/-- The trivialisation is injective on tangent vectors. -/
theorem torusSpeed_injOn (hx : x.1 ∈ sphereProd (withCircles a m)) {u : TorusSpace a m}
    (hu : u ∈ tangentSpace (sphereProd (withCircles a m) ×ˢ (univ : Set ℝ)) x)
    (h : torusSpeed x u = 0) : u = 0 := by
  refine Prod.ext (funext fun j => ?_) (congrArg (fun z : DiscSpace a m => z.2.2) h :)
  rcases j with i | i
  · exact congrFun (congrArg Prod.fst h :) i
  · have h0 : circlePart i u = 0 := circleSpeed_injOn (circlePart_mem hx i)
      (circlePart_tangent hx hu i) (congrFun (congrArg (fun z : DiscSpace a m => z.2.1) h :) i)
    funext j
    fin_cases j
    · exact (congrArg Prod.fst h0 :)
    · exact (congrArg Prod.snd h0 :)

omit [Fintype ι] in
/-- Below height `1` the squared length of the disc coordinates is the height. -/
theorem sum_sq_torusProj (hx : x.1 ∈ sphereProd (withCircles a m)) (h : torusLevel x < 1) :
    ∑ i, (torusProj x).2.1 i ^ 2 = torusLevel x :=
  sum_sq_torusChart (fun i => circlePart_mem hx i) h

omit [Fintype ι] in
/-- The height of a lifted point. -/
theorem torusLevel_torusLift (z : DiscSpace a m) :
    torusLevel (torusLift z) = ∑ i, z.2.1 i ^ 2 :=
  torusHeight_torusParam z.2.1

omit [Fintype ι] in
/-- A lifted point of the unit disc lies on the product with the torus. -/
theorem torusLift_mem {z : DiscSpace a m} (hz : z.1 ∈ sphereProd a)
    (h : ∑ i, z.2.1 i ^ 2 ≤ 1) : (torusLift z).1 ∈ sphereProd (withCircles a m) := by
  rintro (i | i)
  · exact hz i
  · show ∑ j : Fin 2, ![(circleParam (z.2.1 i)).1, (circleParam (z.2.1 i)).2] j ^ 2 = 1
    rw [Fin.sum_univ_two]
    exact circleParam_mem (sq_le_one_of_sum_sq_le_one h i)

omit [Fintype ι] in
/-- The projection inverts the lift on the unit disc. -/
theorem torusProj_torusLift {z : DiscSpace a m} (h : ∑ i, z.2.1 i ^ 2 ≤ 1) :
    torusProj (torusLift z) = z :=
  Prod.ext rfl (Prod.ext (funext fun i => circleChart_circleParam
    (sq_le_one_of_sum_sq_le_one h i)) rfl)

omit [Fintype ι] in
/-- The lift inverts the projection below height `1`. -/
theorem torusLift_torusProj (hx : x.1 ∈ sphereProd (withCircles a m)) (h : torusLevel x < 1) :
    torusLift (torusProj x) = x := by
  refine Prod.ext (funext fun j => ?_) rfl
  rcases j with i | i
  · rfl
  · have h0 := circleParam_circleChart (circlePart_mem hx i)
      (fst_pos_of_height_lt_one (p := fun i => circlePart i x) (fun i => circlePart_mem hx i) h
          i).le
    funext j
    fin_cases j
    · exact (congrArg Prod.fst h0 :)
    · exact (congrArg Prod.snd h0 :)

/-- Below height `1` the trivialisation is the derivative of the projection on tangent vectors. -/
theorem fderiv_torusProj (hx : x.1 ∈ sphereProd (withCircles a m)) (h : torusLevel x < 1)
    {u : TorusSpace a m}
    (hu : u ∈ tangentSpace (sphereProd (withCircles a m) ×ˢ (univ : Set ℝ)) x) :
    fderiv ℝ torusProj x u = torusSpeed x u := by
  have hd : HasFDerivAt torusProj (spherePart.prod ((ContinuousLinearMap.pi fun i =>
      (fderiv ℝ circleChart (circlePart i x)).comp (circlePart i)).prod
        (ContinuousLinearMap.snd ℝ _ ℝ))) x :=
    spherePart.hasFDerivAt.prodMk ((hasFDerivAt_pi.2 fun i =>
      ((contDiff_circleChart.differentiable (by simp) _).hasFDerivAt.comp x
        (circlePart i).hasFDerivAt)).prodMk hasFDerivAt_snd)
  rw [hd.fderiv]
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  exact fderiv_circleChart (circlePart_mem hx i) (circlePart_tangent hx hu i)
    (fst_pos_of_height_lt_one (p := fun i => circlePart i x) (fun i => circlePart_mem hx i) h i)

/-- The heights strictly between `0` and `2` are regular on the product with the torus, along
vectors with last component zero. -/
theorem exists_tangent_torusLevel_ne (hx : x.1 ∈ sphereProd (withCircles a m))
    (h0 : 0 < torusLevel x) (h2 : torusLevel x < 2) :
    ∃ u ∈ tangentSpace (sphereProd (withCircles a m) ×ˢ (univ : Set ℝ)) x,
      u.2 = 0 ∧ fderiv ℝ torusLevel x u ≠ 0 := by
  obtain ⟨v, hv, hne⟩ := exists_tangent_height_ne (p := fun i => circlePart i x)
    (fun i => circlePart_mem hx i) h0 h2
  refine ⟨(fun j => Sum.rec (motive := fun j => Fin (withCircles a m j + 1) → ℝ) 0
    (fun i => ![(v i).1, (v i).2]) j, 0), ?_, rfl, ?_⟩
  · refine (mem_tangentSpace_sphereProd hx).2 ?_
    rintro (i | i)
    · exact Finset.sum_eq_zero fun j _ => mul_zero _
    · show ∑ j : Fin 2, x.1 (Sum.inr i) j * ![(v i).1, (v i).2] j = 0
      rw [Fin.sum_univ_two]
      exact hv i
  · have hd : HasFDerivAt torusLevel ((fderiv ℝ torusHeight fun i => circlePart i x).comp
        (ContinuousLinearMap.pi fun i => circlePart (a := a) i)) x :=
      (contDiff_torusHeight.differentiable (by simp) _).hasFDerivAt.comp x
        (ContinuousLinearMap.pi fun i => circlePart (a := a) i).hasFDerivAt
    rw [hd.fderiv]
    exact hne

section Structure

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {n : ℕ}

/-- The product with the torus has the dimension of the product with the vector space. -/
theorem isSubmanifold_withCircles (hn : n = ∑ i, a i + m + 1) :
    IsSubmanifold n (sphereProd (withCircles a m) ×ˢ (univ : Set ℝ)) := by
  have h := isSubmanifold_sphereProd (W := ℝ) (withCircles a m)
  rwa [Fintype.sum_sum_type, Module.finrank_self, show ∑ i : Fin m, withCircles a m (Sum.inr i) = m
    from by simp, show ∑ i, withCircles a m (Sum.inl i) = ∑ i, a i from rfl, ← hn] at h

/-- **The structure on the product with the torus** that a structure on the product with the
vector space gives. -/
def torusExtension (N : StructuredSubset F E n (DiscSpace a m))
    (hN : N.carrier = sphereProd a ×ˢ univ) (hn : n = ∑ i, a i + m + 1) :
    StructuredSubset F E n (TorusSpace a m) :=
  N.comap (isSubmanifold_withCircles hn) (g := torusProj) (L := torusSpeed)
    (fun x hx => by rw [hN]; exact ⟨torusProj_mem hx.1, mem_univ _⟩)
    (fun x hx u hu => by rw [hN]; exact torusSpeed_mem hx.1 hu)
    (fun x hx u hu h => torusSpeed_injOn hx.1 hu h)
    contDiff_torusProj.continuous.continuousOn continuous_torusSpeed.continuousOn

end Structure

end HigherBord.Torus
