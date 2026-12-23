import Canon.Lemmas.Bordism.Torus.BaseRing

/-!
# Changes of the plane and the circle of a structure

A structure on `B × ℝ²` gives a closed 1-morphism `B × S¹`, the circle round a point of the plane.
It keeps being invertible along paths of structures and under isometric involutions of the plane
that depend smoothly on the point of `B`.

## Main definitions

* `FurtherTheorems.TorusCircles.turnStr`: a structure composed with involutions of the plane.

## Main results

* `FurtherTheorems.TorusCircles.axisInvertible_of_transport`: closed 1-morphisms that correspond.
* `FurtherTheorems.TorusCircles.IsCentrePath.circleInvertible`: paths of structures.
* `FurtherTheorems.TorusCircles.CircleInvertible.turn`: involutions of the plane.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold
  HigherBord HigherBord.Torus
open scoped ContDiff

namespace FurtherTheorems.TorusCircles

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj}

/-- **Closed 1-morphisms that correspond are invertible together**, the line being kept or
reversed. -/
theorem axisInvertible_of_transport {ι ι' : Type} [Fintype ι] [Fintype ι'] {a : ι → ℕ}
    {a' : ι' → ℕ} (hC : IsSymmetricMonoidalComplete C) {N : StructuredSubset F E n (LineSpace a)}
    {N' : StructuredSubset F E n (LineSpace a')} (hN : N.carrier = sphereProd a ×ˢ univ)
    (hN' : N'.carrier = sphereProd a' ×ˢ univ) {g : LineSpace a → LineSpace a'}
    {h : LineSpace a' → LineSpace a} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hgM : MapsTo g N.carrier N'.carrier) (hhM : MapsTo h N'.carrier N.carrier)
    (hhg : LeftInvOn h g N.carrier) (hgh : LeftInvOn g h N'.carrier)
    (hstr : ∀ (v : N.carrier) (u : tangentSpace N.carrier (v : LineSpace a))
      (u' : tangentSpace N'.carrier ((⟨g v, hgM v.2⟩ : N'.carrier) : LineSpace a')),
      (u' : LineSpace a') = fderiv ℝ g v u → N'.total ⟨g v, hgM v.2⟩ u' = N.total v u)
    {ρ : ℝ} (hρ : ρ ≠ 0) (h2 : ∀ v, (h v).2 = ρ * v.2) (hP : AxisInvertible Z N') :
    AxisInvertible Z N := fun s hs m e I hI hm hb => by
  have hs' : ContDiff ℝ ∞ fun v => s (h v) := hs.comp hh
  refine (invHor_congr hC (N.piZero_mk_cell_eq_of_transport N' hg hh hgM hhM hhg hgh hstr _
    (contDiff_pair hs' (contDiff_affineFun.comp contDiff_snd)) (fun v hv => ?_) hI)).2
    (hP _ hs' (m * ρ) e I _ (mul_ne_zero hm hρ) fun v hv => hb _ (hN ▸ hhM (hN' ▸ hv)))
  have hv2 : ρ * (g v).2 = v.2 := by rw [← h2, hhg hv]
  show ![s (h (g v)), affineFun (m * ρ) e (g v).2] = ![s v, affineFun m e v.2]
  rw [hhg hv, affineFun, affineFun, mul_assoc, hv2]

variable {κ : Type} [Fintype κ] {b : κ → ℕ} {hn : n = ∑ i, b i + 2}

section Path

variable {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {N : StructuredSubset F E n V'} {N₀ N₁ : StructuredSubset F E n (PlaneSpace b)}
  {g : ℝ → ((i : κ) → Fin (b i + 1) → ℝ) → V'}
  {L : ℝ → ((i : κ) → Fin (b i + 1) → ℝ) → PlaneSpace b →L[ℝ] V'}

omit [FiniteDimensional ℝ V'] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] in
/-- A path of structures on the product with the plane gives one on the product with a circle. -/
theorem IsCentrePath.ringStr (H : IsCentrePath N N₀ N₁ g L) (hn : n = ∑ i, b i + 2) :
    IsCentrePath N (ringStr hn N₀ H.carrier_left) (ringStr hn N₁ H.carrier_right)
      (fun p x => g p (restPart x))
      fun p x => (L p (restPart x)).comp (ringMap 1 1 (loopPart x)) where
  carrier_left := rfl
  carrier_right := rfl
  continuous_map := H.continuous_map.comp
    (f := fun z : ℝ × ((o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ) => (z.1, restPart z.2))
    (by fun_prop)
  continuous_lin := (H.continuous_lin.comp
    (f := fun z : ℝ × ((o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ) => (z.1, restPart z.2))
    (by fun_prop)).clm_comp (continuous_ringMap.comp
      (f := fun z : ℝ × ((o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ) =>
        ((1 : ℝ), (1 : ℝ), loopPart z.2)) (by fun_prop))
  mem p hp x hx := H.mem p hp _ fun i => hx (some i)
  mem_tangentSpace p hp x hx u hu :=
    H.mem_tangentSpace p hp _ (fun i => hx (some i)) _ (ringMap_mem hx hu _ _ _ _)
  eq_zero p hp x hx u hu h := ringMap_eq_zero hx hu one_ne_zero one_ne_zero
    (H.eq_zero p hp _ (fun i => hx (some i)) _ (ringMap_mem hx hu _ _ _ _) h)
  left x u hv hu hv' hu' := H.left _ _ _ _ _ _
  right x u hv hu hv' hu' := H.right _ _ _ _ _ _

/-- **Structures joined by a path over the zero of the plane** give circles with invertible values
together. -/
theorem IsCentrePath.circleInvertible (H : IsCentrePath N N₀ N₁ g L)
    (hC : IsSymmetricMonoidalComplete C) :
    CircleInvertible Z hn N₀ H.carrier_left ↔ CircleInvertible Z hn N₁ H.carrier_right :=
  (H.ringStr hn).axisInvertible hC

end Path

/-- Isometric involutions of the plane that depend smoothly on the point of the product of the
spheres. -/
structure IsTurn (A : ((i : κ) → Fin (b i + 1) → ℝ) → (Fin (1 + 1) → ℝ) →L[ℝ] Fin (1 + 1) → ℝ) :
    Prop where
  /-- The maps depend smoothly on the point. -/
  contDiff : ContDiff ℝ ∞ A
  /-- The maps are isometries. -/
  sumSq_apply : ∀ x ∈ sphereProd b, ∀ w, sumSq (A x w) = sumSq w
  /-- The maps are involutions. -/
  apply_apply : ∀ x ∈ sphereProd b, ∀ w, A x (A x w) = w

variable {A : ((i : κ) → Fin (b i + 1) → ℝ) → (Fin (1 + 1) → ℝ) →L[ℝ] Fin (1 + 1) → ℝ}

/-- The involutions composed with the point reflection of the plane. -/
theorem IsTurn.neg (hA : IsTurn A) : IsTurn fun x => -A x where
  contDiff := hA.contDiff.neg
  sumSq_apply x hx w := by
    rw [← hA.sumSq_apply x hx w]
    simp [sumSq]
  apply_apply x hx w := by
    simpa using hA.apply_apply x hx w

/-- A structure over the zero of the plane composed with the involutions. -/
def turnStr (N : StructuredSubset F E n (PlaneSpace b)) (hN : N.carrier = sphereProd b ×ˢ univ)
    (hA : IsTurn A) : StructuredSubset F E n (PlaneSpace b) :=
  N.comap N.isSubmanifold (g := fun v => (v.1, 0))
    (L := fun v => (ContinuousLinearMap.id ℝ _).prodMap (A v.1))
    (fun v hv => by rw [hN] at hv ⊢; exact ⟨hv.1, mem_univ _⟩)
    (fun v hv u hu => by
      rw [hN] at hv hu ⊢
      exact (mem_tangentSpace_sphereProd (z := (v.1, 0)) hv.1).2
        ((mem_tangentSpace_sphereProd (u := u) hv.1).1 hu))
    (fun v hv u _ h => by
      rw [hN] at hv
      refine Prod.ext (show u.1 = 0 from congrArg Prod.fst h) ?_
      rw [← hA.apply_apply _ hv.1 u.2, show A v.1 u.2 = 0 from congrArg Prod.snd h, map_zero]
      rfl)
    (by fun_prop)
    (continuous_clm_apply.2 fun u => continuous_const.prodMk
      ((hA.contDiff.continuous.comp continuous_fst).clm_apply continuous_const)).continuousOn

/-- The diffeomorphism of the product with the circle that the involutions give. -/
def loopTurn (A : ((i : κ) → Fin (b i + 1) → ℝ) → (Fin (1 + 1) → ℝ) →L[ℝ] Fin (1 + 1) → ℝ)
    (z : LineSpace (sphereDims b 1)) : LineSpace (sphereDims b 1) :=
  (fun o => match o with
    | none => A (restPart z.1) (loopPart z.1)
    | some i => z.1 (some i), z.2)

/-- The diffeomorphism is smooth. -/
theorem contDiff_loopTurn (hA : IsTurn A) : ContDiff ℝ ∞ (loopTurn A) := by
  refine (contDiff_pi.2 fun o => ?_).prodMk contDiff_snd
  have hp : ∀ o, ContDiff ℝ ∞ fun z : LineSpace (sphereDims b 1) => z.1 o := fun o =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (sphereDims b 1 o + 1) → ℝ) o).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).contDiff (𝕜 := ℝ)
  rcases o with _ | i
  · exact (hA.contDiff.comp (contDiff_pi.2 fun i => hp (some i))).clm_apply (hp none)
  · exact hp (some i)

/-- The derivative of the diffeomorphism. -/
theorem fderiv_loopTurn (hA : IsTurn A) (z u : LineSpace (sphereDims b 1)) :
    fderiv ℝ (loopTurn A) z u = (fun o => match o with
      | none => A (restPart z.1) (loopPart u.1) +
          fderiv ℝ A (restPart z.1) (restPart u.1) (loopPart z.1)
      | some i => u.1 (some i), u.2) := by
  have H := ((contDiff_loopTurn hA).differentiable (by simp) z).hasFDerivAt
  have hp : ∀ o, HasFDerivAt (fun z : LineSpace (sphereDims b 1) => z.1 o)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (sphereDims b 1 o + 1) → ℝ) o).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)) z := fun o =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (sphereDims b 1 o + 1) → ℝ) o).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt
  refine Prod.ext (funext fun o => ?_) (DFunLike.congr_fun (H.snd.unique hasFDerivAt_snd) u)
  rcases o with _ | i
  · exact DFunLike.congr_fun ((hasFDerivAt_pi'.1 H.fst none).unique
      (((hA.contDiff.differentiable (by simp) (restPart z.1)).hasFDerivAt.comp z
        (hasFDerivAt_pi.2 fun i => hp (some i))).clm_apply (hp none))) u
  · exact DFunLike.congr_fun ((hasFDerivAt_pi'.1 H.fst (some i)).unique (hp (some i))) u

/-- The linear maps of the transported structure, with the path that removes the derivative of the
involutions. -/
def turnLift (A : ((i : κ) → Fin (b i + 1) → ℝ) → (Fin (1 + 1) → ℝ) →L[ℝ] Fin (1 + 1) → ℝ) (p : ℝ)
    (x : (o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ) :
    LineSpace (sphereDims b 1) →L[ℝ] PlaneSpace b :=
  ContinuousLinearMap.comp (M₂ := PlaneSpace b) ((ContinuousLinearMap.id ℝ _).prodMap
    (A (restPart x)) + (1 - p) • (ContinuousLinearMap.inr ℝ _ _).comp
      (((fderiv ℝ A (restPart x)).flip (loopPart x)).comp (ContinuousLinearMap.fst ℝ _ _)))
    (ringMap 1 1 (loopPart x))

/-- The linear maps in coordinates. -/
theorem turnLift_apply (p : ℝ) (x : (o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ)
    (u : LineSpace (sphereDims b 1)) : turnLift A p x u =
      (restPart u.1, A (restPart x) (loopPart u.1 + u.2 • loopPart x) +
        (1 - p) • fderiv ℝ A (restPart x) (restPart u.1) (loopPart x)) := by
  simp [turnLift, ringMap_apply]

/-- The linear maps depend continuously on the time and the point. -/
theorem continuous_turnLift (hA : IsTurn A) : Continuous
    fun z : ℝ × ((o : Option κ) → Fin (sphereDims b 1 o + 1) → ℝ) => turnLift A z.1 z.2 :=
  continuous_clm_apply.2 fun u => by
    simp only [turnLift_apply]
    have h₁ := hA.contDiff.continuous
    have h₂ := hA.contDiff.continuous_fderiv (by simp)
    fun_prop

/-- **Involutions of the plane keep circles invertible.** -/
theorem CircleInvertible.turn (hC : IsSymmetricMonoidalComplete C)
    {N : StructuredSubset F E n (PlaneSpace b)} {hN : N.carrier = sphereProd b ×ˢ univ}
    (hP : CircleInvertible Z hn N hN) (hA : IsTurn A) :
    CircleInvertible Z hn (turnStr N hN hA) hN := by
  have hmem : ∀ p x (t : ℝ), x ∈ sphereProd (sphereDims b 1) →
      ∀ u ∈ tangentSpace (sphereProd (sphereDims b 1) ×ˢ (univ : Set ℝ)) (x, t),
        turnLift A p x u ∈ tangentSpace N.carrier (restPart x, 0) := fun p x t hx u hu => by
    rw [hN, turnLift_apply]
    exact (mem_tangentSpace_sphereProd (z := (restPart x, 0)) fun i => hx (some i)).2 fun i =>
      (mem_tangentSpace_sphereProd (z := (x, t)) hx).1 hu (some i)
  have hinj : ∀ p x (t : ℝ), x ∈ sphereProd (sphereDims b 1) →
      ∀ u ∈ tangentSpace (sphereProd (sphereDims b 1) ×ˢ (univ : Set ℝ)) (x, t),
        turnLift A p x u = 0 → u = 0 := fun p x t hx u hu h => by
    rw [turnLift_apply, Prod.mk_eq_zero] at h
    obtain ⟨h₁, h₂⟩ := h
    rw [h₁, map_zero, zero_apply, smul_zero, add_zero] at h₂
    have h₃ := hA.apply_apply (restPart x) (fun i => hx (some i)) (loopPart u.1 + u.2 • loopPart x)
    rw [h₂, map_zero] at h₃
    refine ringMap_eq_zero hx hu one_ne_zero one_ne_zero (Prod.ext h₁ ?_)
    rw [ringMap_apply]
    simpa using h₃.symm
  let P : StructuredSubset F E n (LineSpace (sphereDims b 1)) :=
    N.comap (isSubmanifold_sphereDims_line hn) (g := fun v => (restPart v.1, 0))
      (L := fun v => turnLift A 0 v.1) (fun v hv => hN ▸ ⟨fun i => hv.1 (some i), mem_univ _⟩)
      (fun v hv => hmem 0 v.1 v.2 hv.1) (fun v hv => hinj 0 v.1 v.2 hv.1) (by fun_prop)
      ((continuous_turnLift hA).comp (f := fun v : LineSpace (sphereDims b 1) => ((0 : ℝ), v.1))
        (by fun_prop)).continuousOn
  have hM : MapsTo (loopTurn A) (sphereProd (sphereDims b 1) ×ˢ univ)
      (sphereProd (sphereDims b 1) ×ˢ univ) := fun z hz => by
    refine ⟨?_, mem_univ _⟩
    rintro (_ | i)
    · exact (hA.sumSq_apply (restPart z.1) (fun i => hz.1 (some i)) _).trans (hz.1 none)
    · exact hz.1 (some i)
  have hI : LeftInvOn (loopTurn A) (loopTurn A) (sphereProd (sphereDims b 1) ×ˢ univ) :=
    fun z hz => by
      refine Prod.ext (funext ?_) rfl
      rintro (_ | i)
      exacts [hA.apply_apply (restPart z.1) (fun i => hz.1 (some i)) _, rfl]
  have h₁ : AxisInvertible Z P := by
    refine axisInvertible_of_transport hC (N' := ringStr hn N hN) rfl rfl (contDiff_loopTurn hA)
      (contDiff_loopTurn hA) hM hM hI hI (fun v u u' hu => N.total_congr rfl ?_) one_ne_zero
      (fun v => (one_mul _).symm) hP
    show ringMap 1 1 _ (u' : LineSpace (sphereDims b 1)) = turnLift A 0 _ _
    rw [hu, fderiv_loopTurn hA, turnLift_apply, ringMap_apply]
    refine Prod.ext rfl ?_
    simp only [one_smul, one_mul, sub_zero, map_add, map_smul]
    exact add_right_comm _ _ _
  have H : IsCentrePath N P (ringStr hn (turnStr N hN hA) hN) (fun _ x => (restPart x, 0))
      (turnLift A) := by
    refine ⟨rfl, rfl, by fun_prop, continuous_turnLift hA,
      fun _ _ x hx => hN ▸ ⟨fun i => hx (some i), mem_univ _⟩, fun p _ x hx => hmem p x 0 hx,
      fun p _ x hx => hinj p x 0 hx, fun x u _ _ _ _ => N.total_congr rfl rfl,
      fun x u _ _ _ _ => N.total_congr rfl ?_⟩
    show (ContinuousLinearMap.id ℝ _).prodMap (A (restPart x)) (ringMap 1 1 (loopPart x) u) =
      turnLift A 1 x u
    rw [turnLift_apply, ringMap_apply]
    simp
  exact (H.axisInvertible hC).1 h₁

end FurtherTheorems.TorusCircles
