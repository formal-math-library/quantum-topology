/-
Closed spheres among the components of surfaces in the solid cylinder.
-/
import Canon.BarNatan.EmbeddedSphereRelation
import Canon.Lemmas.BarNatan.CylinderSphere

/-!
# Sphere components of surfaces in the solid cylinder

## Main results

* `BarNatan.EmbeddedCob3.HasSphereComponent.of_boundaryIsotopic`: boundary-preserving isotopies
  carry sphere components to sphere components.
* `BarNatan.EmbeddedCob3.HasSphereComponent.stack_left`,
  `BarNatan.EmbeddedCob3.HasSphereComponent.stack_right`: a sphere component of either of two
  surfaces stays one in their stack.
* `BarNatan.EmbeddedCob3.mem_closure_freeMk_iff`: the span of a set of morphisms in the free
  preadditive category.
-/

open Set Metric CategoryTheory

namespace BarNatan

namespace EmbeddedCob3

open CylinderCobordism

/-! ### Isotopies, unions and stacks -/

/-- A boundary-preserving isotopy carries a set in the cylinder with a sphere component to a set
with a sphere component. -/
theorem HasSphereComponent.of_boundaryIsotopic {C C' : Set (ℂ × ℝ)} (hs : HasSphereComponent C)
    (h : BoundaryIsotopic C C') (hC : C ⊆ solidCylinder) : HasSphereComponent C' := by
  obtain ⟨H, ε, hε, hH, hinv, -, rfl⟩ := h
  obtain ⟨G, hG, hHm, hGm, hp⟩ := hinv 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨p, hpC, hint, ⟨e⟩⟩ := hs
  have hHc : ContinuousOn (H 1) solidCylinder :=
    hH.continuousOn.comp (f := fun q : ℂ × ℝ => ((1 : ℝ), q))
      (continuous_const.prodMk continuous_id).continuousOn
      fun q hq => ⟨⟨zero_le_one, le_rfl⟩, hq⟩
  have hsubC' : H 1 '' C ⊆ solidCylinder := image_subset_iff.2 fun q hq => hHm (hC hq)
  have hGH : ∀ q ∈ C, G (H 1 q) = q := fun q hq => (hp q (hC hq)).1
  have hKsub : connectedComponentIn C p ⊆ solidCylinder :=
    (connectedComponentIn_subset C p).trans hC
  have heq : connectedComponentIn (H 1 '' C) (H 1 p) = H 1 '' connectedComponentIn C p := by
    refine Subset.antisymm (fun q hq => ?_)
      ((hHc.mono hC).image_connectedComponentIn_subset hpC)
    have h1 := ((hG.continuousOn.mono hsubC').image_connectedComponentIn_subset
      (mem_image_of_mem (H 1) hpC)) (mem_image_of_mem G hq)
    rw [hGH p hpC] at h1
    have h2 : G '' (H 1 '' C) = C := by
      rw [image_image, image_congr hGH, image_id']
    rw [h2] at h1
    obtain ⟨q', hq', hqq'⟩ := connectedComponentIn_subset _ _ hq
    refine ⟨q', ?_, hqq'⟩
    rwa [← hqq', hGH q' hq'] at h1
  refine ⟨H 1 p, mem_image_of_mem _ hpC, ?_, ⟨Homeomorph.trans ?_ e⟩⟩
  · rw [heq]
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨hqb, hq0, hq1⟩ := hint hq
    have hqc := hKsub hq
    have hH' := hHm hqc
    obtain ⟨h1, h2, h3⟩ := mem_solidCylinder'.1 hH'
    have hend : ∀ a : ℝ, a = 0 ∨ a = 1 → (H 1 q).2 ≠ a := fun a ha h' => by
      have h4 : (H 1 q).2 < ε ∨ 1 - ε < (H 1 q).2 := by
        rw [h']
        rcases ha with rfl | rfl
        · exact Or.inl hε
        · exact Or.inr (by linarith)
      have h5 := (hp _ hH').1
      rw [(hp _ hH').2.2.2 h4, (hp q hqc).1] at h5
      rw [← h5] at h'
      rcases ha with rfl | rfl
      · exact hq0.ne' h'
      · exact hq1.ne h'
    refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne h1 fun hw => ?_),
      lt_of_le_of_ne h2 (hend 0 (Or.inl rfl)).symm, lt_of_le_of_ne h3 (hend 1 (Or.inr rfl))⟩
    have h6 := ((hp _ hH').2.2.1 hw).2
    rw [(hp q hqc).1] at h6
    rw [← h6, ← mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm] at hw
    exact (mem_ball_zero_iff.1 hqb).ne hw
  · rw [heq]
    refine
      { toFun := fun q => ⟨G q.1, ?_⟩
        invFun := fun q => ⟨H 1 q.1, mem_image_of_mem _ q.2⟩
        left_inv := ?_
        right_inv := fun q => Subtype.ext (hp _ (hKsub q.2)).1
        continuous_toFun := ?_
        continuous_invFun := ?_ }
    · obtain ⟨q', hq', hqq'⟩ := q.2
      rw [← hqq', (hp q' (hKsub hq')).1]
      exact hq'
    · rintro ⟨_, q', hq', rfl⟩
      exact Subtype.ext (congrArg (H 1) (hp q' (hKsub hq')).1)
    · refine Continuous.subtype_mk ?_ _
      exact (hG.continuousOn.mono (image_subset_iff.2 fun q hq => hHm (hKsub hq))).domRestrict
    · refine Continuous.subtype_mk ?_ _
      exact (hHc.mono hKsub).domRestrict

/-- The image under a homeomorphism `Φ` of a sphere component of a compact set `C` is a sphere
component of the union of `Φ '' C` with a closed set `A'`, if `Φ` keeps the points of `C` in the
open cylinder there and outside `A'`. -/
theorem HasSphereComponent.image_union {C A' : Set (ℂ × ℝ)} (Φ : ℂ × ℝ ≃ₜ ℂ × ℝ)
    (hs : HasSphereComponent C) (hC : IsCompact C) (hA' : IsClosed A')
    (hΦ : ∀ q ∈ C, q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 →
      Φ q ∈ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1 ∧ Φ q ∉ A') :
    HasSphereComponent (Φ '' C ∪ A') := by
  obtain ⟨p, hp, hint, ⟨e⟩⟩ := hs
  have h1 : connectedComponentIn (Φ '' C) (Φ p) = Φ '' connectedComponentIn C p := by
    refine Subset.antisymm (fun q hq => ?_)
      (Φ.continuous.continuousOn.image_connectedComponentIn_subset hp)
    have h := Φ.symm.continuous.continuousOn.image_connectedComponentIn_subset
      (mem_image_of_mem Φ hp) (mem_image_of_mem Φ.symm hq)
    rw [Φ.symm_apply_apply, Φ.image_symm, Φ.preimage_image] at h
    exact ⟨Φ.symm q, h, Φ.apply_symm_apply q⟩
  have h2 : connectedComponentIn (Φ '' C ∪ A') (Φ p) = Φ '' connectedComponentIn C p := by
    rw [connectedComponentIn_union_eq (hC.image Φ.continuous) hA' (mem_image_of_mem Φ hp), h1]
    rw [h1, disjoint_left]
    rintro _ ⟨q, hq, rfl⟩
    exact (hΦ q (connectedComponentIn_subset _ _ hq) (hint hq)).2
  refine ⟨Φ p, Or.inl (mem_image_of_mem Φ hp), ?_,
    ⟨((Homeomorph.setCongr h2).trans (Φ.image _).symm).trans e⟩⟩
  rw [h2]
  rintro _ ⟨q, hq, rfl⟩
  exact (hΦ q (connectedComponentIn_subset _ _ hq) (hint hq)).1

/-- A sphere component of a compact set survives adding a closed set that is disjoint from the
set. -/
theorem HasSphereComponent.union {C A' : Set (ℂ × ℝ)} (hs : HasSphereComponent C)
    (hC : IsCompact C) (hA' : IsClosed A') (h : Disjoint C A') :
    HasSphereComponent (C ∪ A') := by
  simpa using hs.image_union (Homeomorph.refl _) hC hA'
    fun q hq hq' => ⟨hq', disjoint_left.1 h hq⟩

/-- The affine change of level `(z, t) ↦ (z, (t + c) / 2)`. -/
noncomputable def halfLevel (c : ℝ) : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  (Homeomorph.refl ℂ).prodCongr
    ((Homeomorph.addRight c).trans (Homeomorph.mulRight₀ (1 / 2) (by norm_num)))

/-- The values of `halfLevel`. -/
theorem halfLevel_apply (c : ℝ) (q : ℂ × ℝ) : halfLevel c q = (q.1, (q.2 + c) / 2) :=
  Prod.ext rfl (mul_one_div _ _)

/-- The stack of two sets as the union of their images under changes of level. -/
theorem stack_eq_halfLevel_union (C D : Set (ℂ × ℝ)) :
    stack C D = halfLevel 0 '' D ∪ halfLevel 1 '' C := by
  rw [stack_eq_union]
  simp only [funext (halfLevel_apply 0), funext (halfLevel_apply 1), add_zero]

/-- A sphere component of the upper of two surfaces is one of their stack. -/
theorem HasSphereComponent.stack_left {C D : Set (ℂ × ℝ)} (hs : HasSphereComponent C)
    (hC : IsCompact C) (hD : IsCompact D) (hDs : D ⊆ solidCylinder) :
    HasSphereComponent (stack C D) := by
  rw [stack_eq_halfLevel_union, union_comm]
  refine hs.image_union _ hC (hD.image (halfLevel 0).continuous).isClosed fun q _ hq => ?_
  obtain ⟨h0, h1, h2⟩ := hq
  rw [halfLevel_apply]
  refine ⟨⟨h0, by linarith, by linarith⟩, ?_⟩
  rintro ⟨q', hq', h⟩
  rw [halfLevel_apply] at h
  have h3 : (q'.2 + 0) / 2 = (q.2 + 1) / 2 := congrArg Prod.snd h
  linarith [(mem_solidCylinder'.1 (hDs hq')).2.2]

/-- A sphere component of the lower of two surfaces is one of their stack. -/
theorem HasSphereComponent.stack_right {C D : Set (ℂ × ℝ)} (hs : HasSphereComponent D)
    (hD : IsCompact D) (hC : IsCompact C) (hCs : C ⊆ solidCylinder) :
    HasSphereComponent (stack C D) := by
  rw [stack_eq_halfLevel_union]
  refine hs.image_union _ hD (hC.image (halfLevel 1).continuous).isClosed fun q _ hq => ?_
  obtain ⟨h0, h1, h2⟩ := hq
  rw [halfLevel_apply]
  refine ⟨⟨h0, by linarith, by linarith⟩, ?_⟩
  rintro ⟨q', hq', h⟩
  rw [halfLevel_apply] at h
  have h3 : (q'.2 + 1) / 2 = (q.2 + 0) / 2 := congrArg Prod.snd h
  linarith [(mem_solidCylinder'.1 (hCs hq')).2.1]

/-- A set in the open cylinder that is homeomorphic to the two-sphere is a sphere component of
itself. -/
theorem hasSphereComponent_of_homeomorph {K : Set (ℂ × ℝ)}
    (hK : K ⊆ ball (0 : ℂ) 1 ×ˢ Ioo (0 : ℝ) 1)
    (e : K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : HasSphereComponent K := by
  obtain ⟨p, hp⟩ := (e.symm ⟨EuclideanSpace.single 0 1, by simp⟩ : K)
  have heq := (isPreconnected_of_homeomorph_sphere e).connectedComponentIn hp
  exact ⟨p, hp, by rw [heq]; exact hK, ⟨(Homeomorph.setCongr heq).trans e⟩⟩

/-! ### Free combinations -/

variable {B : Set ℂ} {S S' T T' : EmbeddedCob3 B}

/-- The coefficient of a morphism of `Cob³(B)` in a formal combination of morphisms. -/
def coeff (x : freeOf S ⟶ freeOf S') (f : S ⟶ S') : ℤ :=
  (show (S ⟶ S') →₀ ℤ from x) f

open Classical in
/-- The coefficients of a single morphism. -/
theorem coeff_freeMk (f g : S ⟶ S') : coeff (freeMk f) g = if f = g then 1 else 0 :=
  Finsupp.single_apply

/-- The coefficients of the zero combination. -/
theorem coeff_zero (f : S ⟶ S') : coeff (0 : freeOf S ⟶ freeOf S') f = 0 :=
  rfl

/-- The coefficients of a difference. -/
theorem coeff_sub (x y : freeOf S ⟶ freeOf S') (f : S ⟶ S') :
    coeff (x - y) f = coeff x f - coeff y f :=
  rfl

/-- A formal combination is the sum of its morphisms, each with its coefficient. -/
theorem eq_sum_coeff (x : freeOf S ⟶ freeOf S') :
    x = (show (S ⟶ S') →₀ ℤ from x).sum fun f n => n • freeMk f := by
  refine (Finsupp.sum_single (show (S ⟶ S') →₀ ℤ from x)).symm.trans
    (Finset.sum_congr rfl fun f _ => ?_)
  exact (congrArg (Finsupp.single f) (mul_one _).symm).trans
    (Finsupp.smul_single _ f 1).symm

/-- The subgroup generated by a set of morphisms consists of the combinations in which no other
morphism occurs. -/
theorem mem_closure_freeMk_iff {s : Set (freeOf S ⟶ freeOf S')} (P : (S ⟶ S') → Prop)
    (hs : ∀ y, y ∈ s ↔ ∃ f, P f ∧ y = freeMk f) (x : freeOf S ⟶ freeOf S') :
    x ∈ AddSubgroup.closure s ↔ ∀ f, ¬ P f → coeff x f = 0 := by
  classical
  constructor
  · intro hx f hf
    refine AddSubgroup.closure_induction (p := fun y _ => coeff y f = 0) ?_ (coeff_zero f)
      ?_ ?_ hx
    · intro y hy
      obtain ⟨g, hg, rfl⟩ := (hs y).1 hy
      rw [coeff_freeMk, if_neg fun h => hf (by rw [← h]; exact hg)]
    · intro y z _ _ hy hz
      show coeff y f + coeff z f = 0
      rw [hy, hz, add_zero]
    · intro y _ hy
      show -coeff y f = 0
      rw [hy, neg_zero]
  · intro h
    rw [eq_sum_coeff x]
    refine AddSubgroup.sum_mem _ fun f hf => zsmul_mem (AddSubgroup.subset_closure ?_) _
    exact (hs _).2 ⟨f, by_contra fun hP => Finsupp.mem_support_iff.1 hf (h f hP), rfl⟩

/-- A subgroup of combinations whose generators are carried by composition with single
morphisms into a second subgroup is carried there by composition with all combinations. -/
theorem comp_mem_closure {s : Set (freeOf S ⟶ freeOf S')} {t : Set (freeOf T ⟶ freeOf T')}
    (h : ∀ (f : T ⟶ S) (g : S' ⟶ T'), ∀ y ∈ s,
      freeMk f ≫ y ≫ freeMk g ∈ AddSubgroup.closure t)
    (a : freeOf T ⟶ freeOf S) (b : freeOf S' ⟶ freeOf T') {x : freeOf S ⟶ freeOf S'}
    (hx : x ∈ AddSubgroup.closure s) : a ≫ x ≫ b ∈ AddSubgroup.closure t := by
  rw [eq_sum_coeff a, eq_sum_coeff b, Finsupp.sum, Finsupp.sum, Preadditive.sum_comp]
  refine AddSubgroup.sum_mem _ fun f _ => ?_
  rw [Preadditive.comp_sum, Preadditive.comp_sum]
  refine AddSubgroup.sum_mem _ fun g _ => ?_
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  refine zsmul_mem (zsmul_mem ?_ _) _
  refine AddSubgroup.closure_induction
    (p := fun y _ => freeMk f ≫ y ≫ freeMk g ∈ AddSubgroup.closure t) (h f g) ?_ ?_ ?_ hx
  · rw [Limits.zero_comp, Limits.comp_zero]
    exact zero_mem _
  · intro y z _ _ hy hz
    rw [Preadditive.add_comp, Preadditive.comp_add]
    exact add_mem hy hz
  · intro y _ hy
    rw [Preadditive.neg_comp, Preadditive.comp_neg]
    exact neg_mem hy

end EmbeddedCob3

end BarNatan
