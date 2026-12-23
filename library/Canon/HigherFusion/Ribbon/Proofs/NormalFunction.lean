/-
A normal function of a family of curves with prescribed values on the faces.
-/
import Canon.Bridge.Proofs.HigherBord.Smoothing.Partition
import Canon.HigherFusion.Ribbon.Proofs.NormalField
import Canon.Lemmas.HigherFusion.Ribbon.SmoothPreimage
import Canon.TangleGeneral.Smoothing.Proofs.FaceExtension

/-!
# Normal functions relative to the faces

A family of curves with a normal field has near it a smooth function to the plane whose zero set
is the family, which is submersive in the slices, horizontally over the intervals of the last
direction, and whose derivative in the slices along the family is aligned with the field.  If on
the face hyperplanes of the parameters such functions are given, compatibly, the function can be
chosen to extend them exactly.  Near a point the extension is a local normal function plus the
alternating
sum of the differences, moved onto the faces in straightened coordinates, so that the family goes
to itself; a partition of unity glues, since all pieces vanish on the family and the maps aligned
with a given one form a convex set.

## Main definitions

* `HigherFusion.Ribbon.FaceFunctions M ν`: compatible normal functions on the face hyperplanes.

## Main results

* `HigherFusion.Ribbon.FaceFunctions.exists_normalFunction`
-/

open scoped ContDiff Topology

open HigherBord Set Filter

noncomputable section

namespace HigherFusion.Ribbon

variable {J : Cell}

/-- The horizontal vectors. -/
def planeInclusion : (Fin 2 → ℝ) →L[ℝ] Fin 3 → ℝ :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0]

/-- A map is onto on the horizontal vectors when it is onto after their inclusion. -/
theorem surjective_comp_planeInclusion {B : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ} :
    Function.Surjective (B.comp planeInclusion) ↔ ∀ w, ∃ v, v 2 = 0 ∧ B v = w := by
  constructor
  · intro h w
    obtain ⟨a, ha⟩ := h w
    exact ⟨planeInclusion a, rfl, ha⟩
  · intro h w
    obtain ⟨v, hv, hw⟩ := h w
    refine ⟨![v 0, v 1], ?_⟩
    have : planeInclusion ![v 0, v 1] = v := by
      funext i
      fin_cases i <;> simp [planeInclusion, hv]
    simp [this, hw]

/-- Being onto after a fixed linear map is an open condition on maps to the plane. -/
theorem isOpen_setOf_surjective_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (P : E →L[ℝ] Fin 3 → ℝ) :
    IsOpen {B : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ | Function.Surjective (B.comp P)} := by
  refine isOpen_iff_mem_nhds.2 fun B hB => ?_
  obtain ⟨S, hS⟩ := (B.comp P).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hB)
  have hc : Continuous fun B' : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ => (B'.comp P).comp S := by fun_prop
  filter_upwards [(Units.isOpen.preimage hc).mem_nhds
    (show IsUnit ((B.comp P).comp S) by rw [hS]; exact isUnit_one)] with B' hB' w
  obtain ⟨u, hu⟩ := hB'
  refine ⟨S ((↑u⁻¹ : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ) w), ?_⟩
  have h := DFunLike.congr_fun u.mul_inv w
  rw [hu] at h
  exact h

/-- Compatible normal functions of a family of curves on the face hyperplanes of the parameters:
open sets of the hyperplanes with functions to the plane whose zero sets are the family and whose
derivatives in the slices are onto, horizontally over the intervals of the last direction, and
are aligned with the normal field along the family. -/
structure FaceFunctions (M : Set (SpacePoint J.dim))
    (ν : SpacePoint J.dim → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) where
  /-- The sets on the hyperplanes. -/
  W : Fin (J.dim + 1) → Set (SpacePoint J.dim)
  /-- The functions. -/
  φ : Fin (J.dim + 1) → SpacePoint J.dim → Fin 2 → ℝ
  isOpen : ∀ j, ∃ O, IsOpen O ∧ W j = O ∩ {y | y.2.1 j = 0}
  subset : ∀ j, W j ⊆ J.tubeSpace
  smooth : ∀ j, ∀ x ∈ W j, ∃ (O : Set (SpacePoint J.dim)) (f : SpacePoint J.dim → Fin 2 → ℝ),
    IsOpen O ∧ x ∈ O ∧ ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' O) ∧
      EqOn f (φ j) (O ∩ W j)
  overlap : ∀ i j, ∀ x ∈ W j, x.2.1 i = 0 → x ∈ W i ∧ φ i x = φ j x
  mem : ∀ j, ∀ x ∈ M, x.2.1 j = 0 → x ∈ W j
  eq_zero_iff : ∀ j, ∀ x ∈ W j, (φ j x = 0 ↔ x ∈ M)
  deriv : ∀ j, ∀ x ∈ W j, x ∈ M → AreAligned (sliceDeriv (φ j) x) (ν x)
  surjective : ∀ j, ∀ x ∈ W j, Function.Surjective (sliceDeriv (φ j) x)
  horizontal : ∀ j, ∀ x ∈ W j, J.InSlab 2 x →
    ∀ w, ∃ v, v 2 = 0 ∧ sliceDeriv (φ j) x v = w

variable {M : Set (SpacePoint J.dim)} {ν : SpacePoint J.dim → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
  (d : FaceFunctions M ν)

/-- The points where a normal function is required. -/
def FaceFunctions.points : Set (SpacePoint J.dim) :=
  M ∪ ⋃ j, d.W j

section Move

variable (T : ((Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)) × (Fin (J.dim + 1) → ℝ) → Fin 3 → ℝ)
  (k : Fin (J.dim + 1)) (I : Finset (Fin (J.dim + 1)))

/-- The arguments at which a point is moved onto a face. -/
def faceArgs (v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)) :
    ((Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)) × (Fin (J.dim + 1) → ℝ) :=
  (spaceCoord (spaceRetract v), (faceProjection I k (retractToSimplex v.2)).1)

/-- A point moved onto a face by `T`. -/
def faceMove (y : SpacePoint J.dim) : SpacePoint J.dim :=
  (T (spaceCoord y, (faceProjection I k y.2).1), faceProjection I k y.2)

/-- The coordinates of a face projection depend smoothly on the coordinates. -/
theorem contDiff_faceProjection_retract :
    ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) =>
      (faceProjection I k (retractToSimplex v.2)).1 := by
  have h := fun i => (contDiff_apply ℝ ℝ i).comp
    ((contDiff_retractToSimplex J.dim).comp (contDiff_snd (E := Fin 3 → ℝ)))
  refine contDiff_pi.2 fun i => ?_
  show ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) =>
    (if i ∈ I then 0 else (retractToSimplex v.2).1 i) +
      (if i = k then ∑ j ∈ I, (retractToSimplex v.2).1 j else 0)
  refine ContDiff.add ?_ ?_
  · split_ifs
    · exact contDiff_const
    · exact h i
  · split_ifs
    · exact ContDiff.sum fun j _ => h j
    · exact contDiff_const

/-- The arguments of a move are smooth in the coordinates. -/
theorem contDiff_faceArgs : ContDiff ℝ ∞ (faceArgs (J := J) k I) :=
  (contDiff_fst.prodMk ((contDiff_retractToSimplex J.dim).comp contDiff_snd)).prodMk
    (contDiff_faceProjection_retract k I)

/-- The arguments at the coordinates of a point. -/
theorem faceArgs_spaceCoord (y : SpacePoint J.dim) :
    faceArgs k I (spaceCoord y) = (spaceCoord y, (faceProjection I k y.2).1) := by
  simp [faceArgs, spaceRetract, retractToSimplex_val]

variable {T k I}
  {Ω : Set (((Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)) × (Fin (J.dim + 1) → ℝ))}
  {U O : Set (SpacePoint J.dim)} {f g : SpacePoint J.dim → Fin 2 → ℝ}

/-- The points that a move defined on an open set carries into an open set form an open set. -/
theorem isOpen_setOf_faceMove (hΩ : IsOpen Ω) (hT : ContDiffOn ℝ ∞ T Ω) (hU : IsOpen U) :
    IsOpen {y | (spaceCoord y, (faceProjection I k y.2).1) ∈ Ω ∧ faceMove T k I y ∈ U} := by
  have h1 : Continuous fun y : SpacePoint J.dim =>
      (spaceCoord y, (faceProjection I k y.2).1) := by
    have h := (contDiff_faceArgs (J := J) k I).continuous.comp (continuous_spaceCoord _)
    simpa [Function.comp_def, faceArgs_spaceCoord] using! h
  exact ((hT.continuousOn.comp h1.continuousOn fun y hy => hy).prodMk
    ((continuous_snd.comp h1).subtype_mk _).continuousOn).isOpen_inter_preimage
      (hΩ.preimage h1) hU

/-- A smooth function after a move is smooth. -/
theorem contDiffOn_comp_faceMove (hT : ContDiffOn ℝ ∞ T Ω)
    (hf : ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' U))
    (hO : ∀ y ∈ O, (spaceCoord y, (faceProjection I k y.2).1) ∈ Ω ∧ faceMove T k I y ∈ U) :
    ContDiffOn ℝ ∞ (fun v => f (faceMove T k I (spaceRetract v))) (spaceRetract ⁻¹' O) := by
  have hr : ∀ y : SpacePoint J.dim, spaceRetract (spaceCoord y) = y := fun y => by
    simp [spaceRetract, retractToSimplex_val]
  refine (hf.comp ((hT.comp (contDiff_faceArgs k I).contDiffOn fun v hv => ?_).prodMk
    (contDiff_faceProjection_retract k I).contDiffOn) fun v hv => ?_).congr fun v _ => ?_
  · exact (hO _ hv).1
  · show spaceRetract (spaceCoord (faceMove T k I (spaceRetract v))) ∈ U
    rw [hr]
    exact (hO _ hv).2
  · exact congrArg f (hr _).symm

end Move

/-- **Local extension of the face functions** at a point, from a local normal function and a way
of moving points onto the faces that keeps the family. -/
theorem FaceFunctions.exists_extension_of_base (hMt : M ⊆ J.tubeSpace)
    {x : SpacePoint J.dim} (hx : x ∈ d.points) {O₀ : Set (SpacePoint J.dim)}
    {f₀ : SpacePoint J.dim → Fin 2 → ℝ} (hO₀ : IsOpen O₀) (hxO₀ : x ∈ O₀)
    (hf₀ : ContDiffOn ℝ ∞ (fun v => f₀ (spaceRetract v)) (spaceRetract ⁻¹' O₀))
    (hf₀M : ∀ y ∈ M, y ∈ O₀ → f₀ y = 0)
    {Ω : Set (((Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)) × (Fin (J.dim + 1) → ℝ))}
    {T : ((Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)) × (Fin (J.dim + 1) → ℝ) → Fin 3 → ℝ}
    (hΩ : IsOpen Ω) (hxΩ : (spaceCoord x, x.2.1) ∈ Ω) (hT : ContDiffOn ℝ ∞ T Ω)
    (hTM : ∀ y s, (spaceCoord y, s.1) ∈ Ω → y ∈ M → (T (spaceCoord y, s.1), s) ∈ M)
    (hTid : ∀ y : SpacePoint J.dim,
      (spaceCoord y, y.2.1) ∈ Ω → T (spaceCoord y, y.2.1) = y.1) :
    ∃ (O : Set (SpacePoint J.dim)) (f : SpacePoint J.dim → Fin 2 → ℝ), IsOpen O ∧ x ∈ O ∧
      O ⊆ J.tubeSpace ∧ ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' O) ∧
      (∀ y ∈ M, y ∈ O → f y = 0) ∧ ((∀ j, x.2.1 j ≠ 0) → f = f₀) ∧
      ∀ j, ∀ y ∈ O, y.2.1 j = 0 → y ∈ d.W j ∧ f y = d.φ j y := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, x.2.1 k ≠ 0 := by
    by_contra h
    exact one_ne_zero (x.2.2.symm.trans (Finset.sum_eq_zero fun i _ =>
      not_not.1 fun hi => h ⟨i, hi⟩))
  let J₀ : Finset (Fin (J.dim + 1)) := Finset.univ.filter fun j => x.2.1 j = 0
  have hJ₀ : ∀ j, j ∈ J₀ ↔ x.2.1 j = 0 := fun j => by simp [J₀]
  have hkI : ∀ I ⊆ J₀, k ∉ I := fun I hI h => hk ((hJ₀ k).1 (hI h))
  have hxW : ∀ j ∈ J₀, x ∈ d.W j := fun j hj => by
    rcases hx with hx | hx
    · exact d.mem j x hx ((hJ₀ j).1 hj)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact (d.overlap j i x hi ((hJ₀ j).1 hj)).1
  have hxt : x ∈ J.tubeSpace := by
    rcases hx with hx | hx
    · exact hMt hx
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      exact d.subset i hi
  choose Of ff hOf hxOf hff hffe using fun j : J₀ => d.smooth j.1 x (hxW j.1 j.2)
  choose Ow hOw hWe using d.isOpen
  have hpr : ∀ I ⊆ J₀, faceProjection I k x.2 = x.2 := fun I hI => Subtype.ext <| funext fun i =>
    show (if i ∈ I then 0 else x.2.1 i) + (if i = k then ∑ j ∈ I, x.2.1 j else 0) = x.2.1 i by
      rw [Finset.sum_eq_zero fun j hj => (hJ₀ j).1 (hI hj)]
      by_cases h : i ∈ I
      · simp [h, (hJ₀ i).1 (hI h)]
      · simp [h]
  have hqx : ∀ I ⊆ J₀, faceMove T k I x = x := fun I hI => by
    simp only [faceMove, hpr I hI, hTid x hxΩ]
  -- the differences moved onto the faces
  let c : Finset (Fin (J.dim + 1)) → SpacePoint J.dim → Fin 2 → ℝ := fun I y =>
    if h : I.Nonempty ∧ I ⊆ J₀ then
      ff ⟨h.1.choose, h.2 h.1.choose_spec⟩ (faceMove T k I y) - f₀ (faceMove T k I y) else 0
  let V : Finset (Fin (J.dim + 1)) → Set (SpacePoint J.dim) := fun I =>
    O₀ ∩ ⋂ j : J₀, {z | j.1 ∈ I → z ∈ Of j ∧ z ∈ Ow j.1}
  have hV : ∀ I, IsOpen (V I) := fun I => by
    refine hO₀.inter (isOpen_iInter_of_finite fun j => ?_)
    by_cases hj : j.1 ∈ I
    · simpa [hj] using! (hOf j).inter (hOw j.1)
    · simp [hj]
  let good : Finset (Fin (J.dim + 1)) → Set (SpacePoint J.dim) := fun I =>
    {y | (spaceCoord y, (faceProjection I k y.2).1) ∈ Ω ∧ faceMove T k I y ∈ V I}
  have hgood : ∀ I, IsOpen (good I) := fun I => isOpen_setOf_faceMove hΩ hT (hV I)
  let O : Set (SpacePoint J.dim) := O₀ ∩ J.tubeSpace ∩
    {y | (spaceCoord y, y.2.1) ∈ Ω} ∩
    (⋂ j : J₀, Of j ∩ Ow j.1) ∩ (⋂ I : {I // I ∈ J₀.powerset}, good I.1) ∩
    {y | ∀ i, x.2.1 i ≠ 0 → y.2.1 i ≠ 0}
  have hΩy : IsOpen {y : SpacePoint J.dim | (spaceCoord y, y.2.1) ∈ Ω} :=
    hΩ.preimage ((continuous_spaceCoord _).prodMk (continuous_subtype_val.comp continuous_snd))
  have hne : IsOpen {y : SpacePoint J.dim | ∀ i, x.2.1 i ≠ 0 → y.2.1 i ≠ 0} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_ne_fun ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
        continuous_const
  have hIf : IsOpen (⋂ I : {I // I ∈ J₀.powerset}, good I.1) :=
    isOpen_iInter_of_finite fun I => hgood I.1
  have hOf' : IsOpen (⋂ j : J₀, Of j ∩ Ow j.1) :=
    isOpen_iInter_of_finite fun j => (hOf j).inter (hOw j.1)
  have hOo : IsOpen O :=
    ((((hO₀.inter J.isOpen_tubeSpace).inter hΩy).inter hOf').inter hIf).inter hne
  have hxO : x ∈ O := by
    refine ⟨⟨⟨⟨⟨hxO₀, hxt⟩, hxΩ⟩, mem_iInter.2 fun j => ⟨hxOf j, ?_⟩⟩,
      mem_iInter.2 fun I => ?_⟩, fun i hi => hi⟩
    · have h := hxW j.1 j.2
      rw [hWe] at h
      exact h.1
    · have hI := Finset.mem_powerset.1 I.2
      refine ⟨by rw [hpr _ hI]; exact hxΩ, by rw [hqx _ hI]; exact hxO₀,
        mem_iInter.2 fun j _ => ?_⟩
      rw [hqx _ hI]
      have h := hxW j.1 j.2
      rw [hWe] at h
      exact ⟨hxOf j, h.1⟩
  -- the moved point on a face
  have hqW : ∀ y ∈ O, ∀ I ⊆ J₀, ∀ j (hj : j ∈ I) (hj₀ : j ∈ J₀),
      faceMove T k I y ∈ Of ⟨j, hj₀⟩ ∧ faceMove T k I y ∈ Ow j ∧
        faceMove T k I y ∈ d.W j ∧
        ff ⟨j, hj₀⟩ (faceMove T k I y) = d.φ j (faceMove T k I y) :=
      fun y hy I hI j hj hj₀ => by
    obtain ⟨h1, h2⟩ := mem_iInter.1
      (mem_iInter.1 hy.1.2 ⟨I, Finset.mem_powerset.2 hI⟩).2.2 ⟨j, hj₀⟩ hj
    have hW : faceMove T k I y ∈ d.W j := by
      rw [hWe]
      exact ⟨h2, faceProjection_apply_mem (hkI I hI) _ hj⟩
    exact ⟨h1, h2, hW, hffe ⟨j, hj₀⟩ ⟨h1, hW⟩⟩
  refine ⟨O, fun y => f₀ y + ∑ I ∈ J₀.powerset.erase ∅, ((-1 : ℝ) ^ (I.card + 1)) • c I y,
    hOo, hxO, fun y hy => hy.1.1.1.1.2, ?_, fun y hyM hy => ?_, fun hne => ?_,
    fun j y hy hj => ?_⟩
  · refine (hf₀.mono fun v hv => hv.1.1.1.1.1).add (ContDiffOn.sum fun I hI => ?_)
    refine ContDiffOn.const_smul _ ?_
    by_cases h : I.Nonempty ∧ I ⊆ J₀
    · simp only [c, dif_pos h]
      exact ((contDiffOn_comp_faceMove (O := O) hT (hff _) fun y hy =>
          ⟨(mem_iInter.1 hy.1.2 ⟨I, Finset.mem_powerset.2 h.2⟩).1,
            (hqW y hy I h.2 _ h.1.choose_spec (h.2 h.1.choose_spec)).1⟩).sub
        (contDiffOn_comp_faceMove (O := O) hT hf₀ fun y hy =>
          ⟨(mem_iInter.1 hy.1.2 ⟨I, Finset.mem_powerset.2 h.2⟩).1,
            (mem_iInter.1 hy.1.2 ⟨I, Finset.mem_powerset.2 h.2⟩).2.1⟩))
    · simp only [c, dif_neg h]
      exact contDiffOn_const
  · simp only [hf₀M y hyM hy.1.1.1.1.1, zero_add]
    refine Finset.sum_eq_zero fun I hI => ?_
    obtain ⟨hne, hI⟩ := Finset.mem_erase.1 hI
    have h : I.Nonempty ∧ I ⊆ J₀ :=
      ⟨Finset.nonempty_iff_ne_empty.2 hne, Finset.mem_powerset.1 hI⟩
    simp only [c, dif_pos h]
    let j : J₀ := ⟨h.1.choose, h.2 h.1.choose_spec⟩
    have hg := mem_iInter.1 hy.1.2 ⟨I, Finset.mem_powerset.2 h.2⟩
    have hqM : faceMove T k I y ∈ M := hTM y _ hg.1 hyM
    obtain ⟨-, -, hW, he⟩ := hqW y hy I h.2 j.1 h.1.choose_spec j.2
    rw [he, (d.eq_zero_iff _ _ hW).2 hqM, hf₀M _ hqM hg.2.1, sub_self, smul_zero]
  · have he : J₀ = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => hne j ((hJ₀ j).1 hj)
    funext y
    simp [he]
  · have hj₀ : j ∈ J₀ := (hJ₀ j).2 (not_not.1 fun h => hy.2 j h hj)
    have hyO := mem_iInter.1 hy.1.1.2 ⟨j, hj₀⟩
    have hyW : y ∈ d.W j := by
      rw [hWe]
      exact ⟨hyO.2, hj⟩
    refine ⟨hyW, ?_⟩
    have hfix : faceMove T k {j} y = y := by
      have hp : faceProjection ({j} : Finset (Fin (J.dim + 1))) k y.2 = y.2 := by
        rw [← insert_empty_eq, faceProjection_insert
          (by simpa using fun (h : k = j) => hk ((hJ₀ k).1 (h ▸ hj₀))) hj]
        exact Subtype.ext (funext fun i => by simp [faceProjection])
      simp only [faceMove, hp, hTid y hy.1.1.1.2]
    beta_reduce
    rw [TangleGeneral.sum_erase_empty_neg_one_pow_smul hj₀ (fun I => c I y) fun I hI hne => ?_]
    · have h : ({j} : Finset (Fin (J.dim + 1))).Nonempty ∧ {j} ⊆ J₀ :=
        ⟨Finset.singleton_nonempty j, Finset.singleton_subset_iff.2 hj₀⟩
      have hch : h.1.choose = j := Finset.mem_singleton.1 h.1.choose_spec
      simp only [c, dif_pos h, hch, hfix, hffe ⟨j, hj₀⟩ ⟨hyO.1, hyW⟩, add_sub_cancel]
    · have hIJ : I ⊆ J₀ := hI.trans (Finset.erase_subset _ _)
      have hins : insert j I ⊆ J₀ := Finset.insert_subset hj₀ hIJ
      have h : (insert j I).Nonempty ∧ insert j I ⊆ J₀ := ⟨Finset.insert_nonempty j I, hins⟩
      have h' : I.Nonempty ∧ I ⊆ J₀ := ⟨hne, hIJ⟩
      have hq : faceMove T k (insert j I) y = faceMove T k I y := by
        simp only [faceMove, faceProjection_insert (hkI _ hins) hj]
      simp only [c, dif_pos h, dif_pos h']
      obtain ⟨-, -, hW, he⟩ := hqW y hy _ hins _ h.1.choose_spec (hins h.1.choose_spec)
      obtain ⟨-, -, hW', he'⟩ := hqW y hy _ hIJ _ h'.1.choose_spec (hIJ h'.1.choose_spec)
      rw [he, he', hq]
      rw [hq] at hW
      rw [hWe] at hW
      rw [(d.overlap h.1.choose h'.1.choose _ hW' hW.2).2]

/-- Every point where a normal function is required has a local one extending the face
functions, with derivative in the slices aligned with the field along the family. -/
theorem FaceFunctions.exists_localExtension (hν : IsNormalField M ν)
    (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) (hMt : M ⊆ J.tubeSpace)
    {x : SpacePoint J.dim} (hx : x ∈ d.points) :
    ∃ (O : Set (SpacePoint J.dim)) (f : SpacePoint J.dim → Fin 2 → ℝ), IsOpen O ∧ x ∈ O ∧
      O ⊆ J.tubeSpace ∧ ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' O) ∧
      (∀ y ∈ M, y ∈ O → f y = 0 ∧ AreAligned (sliceDeriv f y) (ν y)) ∧
      ∀ j, ∀ y ∈ O, y.2.1 j = 0 → y ∈ d.W j ∧ f y = d.φ j y := by
  by_cases hxM : x ∈ M
  · obtain ⟨O₀, f₀, hO₀, hxO₀, hf₀, hf₀M, hf₀x⟩ := hν.exists_localFunction hM hxM
    obtain ⟨Ω, T, -, -, hΩ, hxΩ, hT, -, -, -, hTM, hTid, -⟩ := exists_straightening hM hxM
    obtain ⟨O, f, hO, hxO, hOt, hf, hf0, hfe, hfW⟩ :=
      d.exists_extension_of_base hMt hx hO₀ hxO₀ hf₀ hf₀M hΩ hxΩ hT hTM hTid
    have h : AreAligned (sliceDeriv f x) (ν x) := by
      by_cases hj : ∃ j, x.2.1 j = 0
      · obtain ⟨j, hj⟩ := hj
        obtain ⟨hxW, -⟩ := hfW j x hxO hj
        rw [show sliceDeriv f x = sliceDeriv (d.φ j) x from Filter.EventuallyEq.fderiv_eq (by
          filter_upwards [(hO.preimage (continuous_id.prodMk continuous_const)).mem_nhds
            (show x.1 ∈ (fun v => (v, x.2)) ⁻¹' O from hxO)] with v hv
          exact (hfW j (v, x.2) hv hj).2)]
        exact d.deriv j x hxW hxM
      · rw [hfe fun j h => hj ⟨j, h⟩, hf₀x]
        exact AreAligned.refl _
    obtain ⟨U, hU, hxU, hUM⟩ := hν.eventually_aligned hM hO hf hf0 hxM hxO h
    exact ⟨O ∩ U, f, hO.inter hU, ⟨hxO, hxU⟩, inter_subset_left.trans hOt,
      hf.mono fun v hv => hv.1, fun y hy hyO => ⟨hf0 y hy hyO.1, (hUM y hy hyO.2).2⟩,
      fun j y hy => hfW j y hy.1⟩
  · have hxt : x ∈ J.tubeSpace := by
      rcases hx with hx | hx
      · exact hMt hx
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact d.subset i hi
    let e : SpacePoint J.dim → Total 0 3 J.dim := fun y => (0, y)
    let N : Set (SpacePoint J.dim) :=
      e ⁻¹' (closure {t : Total 0 3 J.dim | t.2 ∈ M})ᶜ
    have hN : IsOpen N := isClosed_closure.isOpen_compl.preimage (by fun_prop)
    have hNM : ∀ y ∈ N, y ∉ M := fun y hy hyM => hy (subset_closure hyM)
    have hxN : x ∈ N := fun h => hxM (hM.mem_of_mem_closure h hxt.1 :)
    have hr : ∀ y : SpacePoint J.dim, spaceRetract (spaceCoord y) = y := fun y => by
      simp [spaceRetract, retractToSimplex_val]
    suffices h : ∃ (O : Set (SpacePoint J.dim)) (f : SpacePoint J.dim → Fin 2 → ℝ),
        IsOpen O ∧ x ∈ O ∧ O ⊆ J.tubeSpace ∧
        ContDiffOn ℝ ∞ (fun v => f (spaceRetract v)) (spaceRetract ⁻¹' O) ∧
        (∀ y ∈ M, y ∈ O → f y = 0) ∧ ((∀ j, x.2.1 j ≠ 0) → f = fun _ => 0) ∧
        ∀ j, ∀ y ∈ O, y.2.1 j = 0 → y ∈ d.W j ∧ f y = d.φ j y by
      obtain ⟨O, f, hO, hxO, hOt, hf, -, -, hfW⟩ := h
      exact ⟨O ∩ N, f, hO.inter hN, ⟨hxO, hxN⟩, inter_subset_left.trans hOt,
        hf.mono fun v hv => hv.1, fun y hy hyO => absurd hy (hNM y hyO.2),
        fun j y hy => hfW j y hy.1⟩
    refine d.exists_extension_of_base hMt hx (f₀ := fun _ => 0) hN hxN contDiffOn_const
      (fun y hy hy' => absurd hy (hNM y hy'))
      (Ω := Prod.fst ⁻¹' (spaceRetract ⁻¹' N)) (T := fun z => z.1.1)
      ((hN.preimage (continuous_spaceRetract _)).preimage continuous_fst) ?_
      (contDiff_fst.comp contDiff_fst).contDiffOn (fun y s hy hyM => ?_) (fun y _ => rfl)
    · show spaceRetract (spaceCoord x) ∈ N
      rwa [hr]
    · have h : spaceRetract (spaceCoord y) ∈ N := hy
      rw [hr] at h
      exact absurd hyM (hNM y h)

/-- The local extensions glue to one function near the family and the sets on the faces. -/
theorem FaceFunctions.exists_glued (hν : IsNormalField M ν)
    (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) (hMt : M ⊆ J.tubeSpace) :
    ∃ (O : Set (SpacePoint J.dim)) (φ : SpacePoint J.dim → Fin 2 → ℝ), IsOpen O ∧
      O ⊆ J.tubeSpace ∧ d.points ⊆ O ∧
      ContDiffOn ℝ ∞ (fun v => φ (spaceRetract v)) (spaceRetract ⁻¹' O) ∧
      (∀ y ∈ M, φ y = 0 ∧ AreAligned (sliceDeriv φ y) (ν y)) ∧
      ∀ j, ∀ y ∈ O, y.2.1 j = 0 → y ∈ d.W j ∧ φ y = d.φ j y := by
  classical
  choose O f hO hxO hOt hf hfM hfW using
    fun i : d.points => d.exists_localExtension hν hM hMt i.2
  let U : d.points → Set ((Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ)) :=
    fun i => spaceRetract ⁻¹' O i
  have hU : ∀ i, IsOpen (U i) := fun i => (hO i).preimage (continuous_spaceRetract _)
  obtain ⟨ρ, hρ⟩ := exists_smoothPartition (isOpen_iUnion hU) U hU Subset.rfl
  let g : d.points → (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) → Fin 2 → ℝ :=
    fun i v => f i (spaceRetract v)
  have hr : ∀ y : SpacePoint J.dim, spaceRetract (spaceCoord y) = y := fun y => by
    simp [spaceRetract, retractToSimplex_val]
  have hmem : ∀ y : SpacePoint J.dim, y ∈ ⋃ i, O i → spaceCoord y ∈ ⋃ i, U i := fun y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨i, show spaceRetract (spaceCoord y) ∈ O i by rwa [hr]⟩
  have hglue := hρ.contDiffOn_glue (g := g) (Z := univ) isOpen_univ hU fun i =>
    (hf i).mono inter_subset_left
  rw [inter_univ] at hglue
  have hret : ContDiff ℝ ∞ fun v : (Fin 3 → ℝ) × (Fin (J.dim + 1) → ℝ) =>
      spaceCoord (spaceRetract v) :=
    contDiff_fst.prodMk ((contDiff_retractToSimplex _).comp contDiff_snd)
  refine ⟨⋃ i, O i, fun y => ∑ᶠ i, ρ i (spaceCoord y) • g i (spaceCoord y), isOpen_iUnion hO,
    iUnion_subset hOt, fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hxO _⟩,
    hglue.comp hret.contDiffOn fun v hv => hmem _ hv, fun y hy => ?_, fun j y hy hj => ?_⟩
  · obtain ⟨t, N, hN, hyN, -, hNU, hsum, heq⟩ :=
      hρ.exists_eqOn_sum g (hmem y (mem_iUnion.2 ⟨⟨y, Or.inl hy⟩, hxO _⟩))
    have hyO : ∀ i ∈ t, y ∈ O i := fun i hi => hr y ▸ hNU i hi hyN
    constructor
    · refine (heq hyN).trans (Finset.sum_eq_zero fun i hi => ?_)
      simp [g, hr, (hfM i y hy (hyO i hi)).1]
    · have hev : (fun v => ∑ᶠ i, ρ i (v, y.2.1) • g i (v, y.2.1)) =ᶠ[𝓝 y.1]
          fun v => ∑ i ∈ t, ρ i (v, y.2.1) • f i (v, y.2) := by
        filter_upwards [(hN.preimage (continuous_id.prodMk continuous_const)).mem_nhds
          (show y.1 ∈ (fun v => (v, y.2.1)) ⁻¹' N from hyN)] with v hv
        refine (heq hv).trans (Finset.sum_congr rfl fun i _ => ?_)
        simp [g, spaceRetract, retractToSimplex_val]
      have hd : HasFDerivAt (fun v => ∑ i ∈ t, ρ i (v, y.2.1) • f i (v, y.2))
          (∑ i ∈ t, ρ i (spaceCoord y) • sliceDeriv (f i) y) y.1 := by
        refine HasFDerivAt.fun_sum fun i hi => ?_
        have hρd : DifferentiableAt ℝ (fun v => ρ i (v, y.2.1)) y.1 :=
          (((hρ.contDiffOn i).differentiableOn (by simp)).differentiableAt
            ((isOpen_iUnion hU).mem_nhds (mem_iUnion.2 ⟨i, hNU i hi hyN⟩))).comp y.1
              (f := fun v => (v, y.2.1))
              ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const y.2.1))
        have h := hρd.hasFDerivAt.smul (hasFDerivAt_sliceDeriv (hO i) (hf i) (hyO i hi)).1
        simp only [(hfM i y hy (hyO i hi)).1, Prod.mk.eta] at h
        simpa using h
      rw [sliceDeriv, (hd.congr_of_eventuallyEq hev).fderiv]
      exact (convex_setOf_areAligned (ν y)).sum_mem (fun i _ => hρ.nonneg i _) (hsum _ hyN)
        fun i hi => (hfM i y hy (hyO i hi)).2
  · obtain ⟨t, N, -, hyN, -, hNU, hsum, heq⟩ := hρ.exists_eqOn_sum g (hmem y hy)
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hy
    refine ⟨(hfW i₀ j y hi₀ hj).1, (heq hyN).trans ?_⟩
    calc ∑ i ∈ t, ρ i (spaceCoord y) • g i (spaceCoord y)
        = ∑ i ∈ t, ρ i (spaceCoord y) • d.φ j y := Finset.sum_congr rfl fun i hi => by
          simp [g, hr, (hfW i j y (hr y ▸ hNU i hi hyN) hj).2]
      _ = d.φ j y := by rw [← Finset.sum_smul, hsum _ hyN, one_smul]

/-- **A normal function of a family of curves, exact on the faces**: a smooth function to the
plane on an open part of the strand region around the family, with the family as zero set, onto
derivatives in the slices, horizontally over the intervals of the last direction, aligned with
the field along the family, whose domain and values on the face hyperplanes are the given ones. -/
theorem FaceFunctions.exists_normalFunction (hν : IsNormalField M ν)
    (hM : IsFamily 1 J.I {t : Total 0 3 J.dim | t.2 ∈ M}) (hMt : M ⊆ J.tubeSpace) :
    ∃ (O : Set (SpacePoint J.dim)) (φ : SpacePoint J.dim → Fin 2 → ℝ), IsOpen O ∧
      O ⊆ J.tubeSpace ∧ M ⊆ O ∧
      ContDiffOn ℝ ∞ (fun v => φ (spaceRetract v)) (spaceRetract ⁻¹' O) ∧
      (∀ y ∈ O, φ y = 0 ↔ y ∈ M) ∧ (∀ y ∈ M, AreAligned (sliceDeriv φ y) (ν y)) ∧
      (∀ y ∈ O, Function.Surjective (sliceDeriv φ y) ∧
        (J.InSlab 2 y → ∀ w, ∃ v, v 2 = 0 ∧ sliceDeriv φ y v = w)) ∧
      ∀ j, O ∩ {y | y.2.1 j = 0} = d.W j ∧ EqOn φ (d.φ j) (d.W j) := by
  obtain ⟨O₀, φ, hO₀, hOt, hpts, hφ, hφM, hφW⟩ := d.exists_glued hν hM hMt
  have hc := continuousOn_sliceDeriv hO₀ hφ
  have hr : ∀ y : SpacePoint J.dim, spaceRetract (spaceCoord y) = y := fun y => by
    simp [spaceRetract, retractToSimplex_val]
  have hφc : ContinuousOn φ O₀ := by
    refine (hφ.continuousOn.comp (continuous_spaceCoord _).continuousOn fun y hy => ?_).congr
      fun y _ => (congrArg φ (hr y)).symm
    show spaceRetract (spaceCoord y) ∈ O₀
    rwa [hr]
  let A := {B : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ | Function.Surjective B}
  let A' := {B : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ | Function.Surjective (B.comp planeInclusion)}
  have hA : IsOpen A := by
    simpa using! isOpen_setOf_surjective_comp (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
  let O := O₀ ∩ sliceDeriv φ ⁻¹' A ∩
    (O₀ ∩ {y | J.InSlab 2 y}ᶜ ∪ O₀ ∩ sliceDeriv φ ⁻¹' A') ∩
    interior {y | φ y = 0 → y ∈ M}
  have hO : IsOpen O :=
    ((hc.isOpen_inter_preimage hO₀ hA).inter ((hO₀.inter
      (J.isClosed_setOf_inSlab 2).isOpen_compl).union
        (hc.isOpen_inter_preimage hO₀ (isOpen_setOf_surjective_comp _)))).inter isOpen_interior
  have hW : ∀ j, ∀ y ∈ d.W j, sliceDeriv φ y = sliceDeriv (d.φ j) y := fun j y hy => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    have hyj : y.2.1 j = 0 := by
      obtain ⟨O', -, he⟩ := d.isOpen j
      exact (he ▸ hy : y ∈ O' ∩ {z | z.2.1 j = 0}).2
    filter_upwards [(hO₀.preimage (continuous_id.prodMk continuous_const)).mem_nhds
      (show y.1 ∈ (fun v => (v, y.2)) ⁻¹' O₀ from hpts (Or.inr (mem_iUnion.2 ⟨j, hy⟩)))]
      with v hv
    exact (hφW j (v, y.2) hv hyj).2
  have hMO : M ⊆ O := fun y hy => by
    have hyO : y ∈ O₀ := hpts (Or.inl hy)
    refine ⟨⟨⟨hyO, show Function.Surjective (sliceDeriv φ y) from
      (hφM y hy).2.surjective LinearMap.id (hν.surjective y hy)⟩, ?_⟩, ?_⟩
    · by_cases hs : J.InSlab 2 y
      · refine Or.inr ⟨hyO, (hφM y hy).2.surjective planeInclusion.toLinearMap ?_⟩
        exact surjective_comp_planeInclusion.2 fun w => hν.exists_horizontal hM hy hs w
      · exact Or.inl ⟨hyO, hs⟩
    · have hmem : spaceCoord y ∈ spaceRetract ⁻¹' O₀ := by
        show spaceRetract (spaceCoord y) ∈ O₀
        rwa [hr]
      obtain ⟨Ψ, hΨ, hev⟩ := exists_contDiff_eventuallyEq
        (hO₀.preimage (continuous_spaceRetract _)) hmem hφ
      have hsurj : Function.Surjective (coordDeriv Ψ y) := by
        rw [coordDeriv, hev.fderiv_eq, ← coordDeriv, ← (hasFDerivAt_sliceDeriv hO₀ hφ hyO).2]
        exact (hφM y hy).2.surjective LinearMap.id (hν.surjective y hy)
      have hev' : ∀ᶠ z in 𝓝 y, Ψ (spaceCoord z) = φ z := by
        filter_upwards [(continuous_spaceCoord _).continuousAt.eventually hev] with z hz
        rw [hz, hr]
      have h0 : ∀ᶠ z in 𝓝 y, z ∈ M → Ψ (spaceCoord z) = 0 := by
        filter_upwards [hev'] with z hz hzM
        rw [hz, (hφM z hzM).1]
      refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [eventually_mem_iff hM hy hΨ hsurj h0, hev'] with z hz hz' hz0
      exact hz.2 (hz'.trans hz0)
  refine ⟨O, φ, hO, inter_subset_left.trans (inter_subset_left.trans
      (inter_subset_left.trans hOt)), hMO,
    hφ.mono fun v hv => hv.1.1.1, fun y hy => ⟨interior_subset hy.2, fun h => (hφM y h).1⟩,
    fun y hy => (hφM y hy).2, fun y hy => ⟨hy.1.1.2, fun hs => ?_⟩, fun j => ⟨?_, ?_⟩⟩
  · rcases hy.1.2 with h | h
    · exact absurd hs h.2
    · exact surjective_comp_planeInclusion.1 h.2
  · ext y
    refine ⟨fun hy => (hφW j y hy.1.1.1.1 hy.2).1, fun hy => ?_⟩
    have hyj : y.2.1 j = 0 := by
      obtain ⟨O', -, he⟩ := d.isOpen j
      exact (he ▸ hy : y ∈ O' ∩ {z | z.2.1 j = 0}).2
    have hyO : y ∈ O₀ := hpts (Or.inr (mem_iUnion.2 ⟨j, hy⟩))
    by_cases hyM : y ∈ M
    · exact ⟨hMO hyM, hyj⟩
    refine ⟨⟨⟨⟨hyO, show Function.Surjective (sliceDeriv φ y) by
      rw [hW j y hy]; exact d.surjective j y hy⟩, ?_⟩, ?_⟩, hyj⟩
    · by_cases hs : J.InSlab 2 y
      · refine Or.inr ⟨hyO, surjective_comp_planeInclusion.2 ?_⟩
        rw [hW j y hy]
        exact d.horizontal j y hy hs
      · exact Or.inl ⟨hyO, hs⟩
    · have hne : φ y ≠ 0 := by
        rw [(hφW j y hyO hyj).2]
        exact fun h => hyM ((d.eq_zero_iff j y hy).1 h)
      refine mem_interior_iff_mem_nhds.2 ?_
      filter_upwards [(hφc.continuousAt (hO₀.mem_nhds hyO)).eventually_ne hne] with z hz h
      exact absurd h hz
  · intro y hy
    have hyj : y.2.1 j = 0 := by
      obtain ⟨O', -, he⟩ := d.isOpen j
      exact (he ▸ hy : y ∈ O' ∩ {z | z.2.1 j = 0}).2
    exact (hφW j y (hpts (Or.inr (mem_iUnion.2 ⟨j, hy⟩))) hyj).2

end HigherFusion.Ribbon

end
