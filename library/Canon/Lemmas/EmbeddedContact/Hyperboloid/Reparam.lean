/-
The relative invariants do not depend on the parametrisation of the plane.
-/
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Invariants
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Coordinate

/-!
# Other parametrisations of the plane

A curve with positive ends and the image of the plane has the relative Chern and intersection
numbers of the plane, since a change of coordinate by a biholomorphism keeps the local signs.

## Main results

* `EmbeddedContact.Hyperboloid.hasRelativeChernNumber_plane_of_curve`.
* `EmbeddedContact.Hyperboloid.hasRelativeIntersection_plane_of_curve`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3 Manifold3.RadialForm ContinuousLog

noncomputable section

namespace EmbeddedContact.Hyperboloid

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The coordinate of a point of the sphere off infinity. -/
def back (x : OnePoint ℂ) : ℂ := x.elim 0 id

theorem contMDiffOn_back : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ back plane.interior := fun x hx => by
  obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
  exact (StandardTube.contMDiffAt_of_coe
    (show ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v : ℂ => v) w from contMDiffAt_id)).contMDiffWithinAt

/-- The composition of a linear map with a multiplication, on the two coordinate vectors. -/
theorem apply_mul {E : Type*} [AddCommGroup E] [Module ℝ E] {L : ℂ → E}
    (hL : ∀ (a b : ℝ) (x y : ℂ), L (a • x + b • y) = a • L x + b • L y) (c : ℂ) :
    L (c * 1) = c.re • L 1 + c.im • L Complex.I ∧
      L (c * Complex.I) = (-c.im) • L 1 + c.re • L Complex.I := by
  rw [← hL, ← hL]
  constructor <;> congr 1 <;> apply Complex.ext <;> simp

variable {u : Parametrisation Space3}

/-- A multiplication before two vectors scales the exterior derivative by its square. -/
theorem extDeriv_mul (p : Space3) (L : ℂ →L[ℝ] Space3) (c : ℂ) :
    Manifold.extDeriv (𝓡 3) form p ![L (c * 1), L (c * Complex.I)] =
      Complex.normSq c * Manifold.extDeriv (𝓡 3) form p ![L 1, L Complex.I] := by
  obtain ⟨e1, e2⟩ := apply_mul (L := L) (fun a b x y => by rw [map_add, map_smul, map_smul]) c
  refine ((extDeriv_form p _ _).trans ?_).trans
    (congrArg (Complex.normSq c * ·) (extDeriv_form p _ _).symm)
  rw [e1, e2]
  simp [triple, Complex.normSq_apply]
  ring

/-- The relative Chern number of a curve with the image of the plane is one of the plane. -/
theorem hasRelativeChernNumber_plane_of_curve {F : Space3 → Space3} (hF : ContDiff ℝ ∞ F)
    (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) (hu : u.IsCurve form structureMap)
    (him : u.image = range planeFun) (hpos : ∀ p ∈ u.punctures, ∃ C m, u.IsEnd form p 1 C m)
    {c : ℤ} (h : HasRelativeChernNumber form F u c) :
    HasRelativeChernNumber form F plane c := by
  classical
  obtain ⟨k, hran, hinj, hk, hkK, hmap, hdk⟩ := exists_inverse_coordinate hu him hpos
  obtain ⟨-, hT2, -⟩ := id hu
  obtain ⟨-, s, K, hK, hKi, hs, hsker, hout, Z, hZ, hsign, hsum⟩ := h
  have hki : ∀ w, k w ∈ u.interior := fun w => hran ▸ mem_range_self w
  have hmk : MapsTo (fun x => k (back x)) plane.interior u.interior := fun x _ => hki _
  have hkb := hk.comp_contMDiffOn contMDiffOn_back
  let s' : OnePoint ℂ → Space3 := fun x => s (k (back x))
  have hs2 : ∀ z ∈ u.interior, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space3) s z := fun z hz => by
    have h2 := (Bundle.contMDiffAt_totalSpace.1
      (hs.contMDiffAt (isOpen_interior.mem_nhds hz))).2
    have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space3) ∞ s z := by
      simpa [tangentBundleCore_coordChange_model_space] using h2
    exact h3.mdifferentiableAt (by simp)
  have hsec : ∀ (g : u.Domain → Space3) (z : u.Domain) (f : u.Domain → Space3),
      sectionDeriv f g z = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space3) g z := fun g z f => by
    rw [sectionDeriv]
    congr 1
    funext z'
    simp [tangentCoordChange]
  have hsgn : ∀ w : ℂ, zeroSign form (fun z => (plane.map z).2) s' (w : OnePoint ℂ) =
      zeroSign form (fun z => (u.map z).2) s (k w) := fun w => by
    obtain ⟨a, ha, hkw⟩ := hdk w
    set D : ℂ →L[ℝ] Space3 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space3) s (k w) with hD
    have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space3) (fun v : ℂ => s' v) w
        (D.comp (a • ContinuousLinearMap.id ℝ ℂ)) :=
      (hs2 _ (hki w)).hasMFDerivAt.comp w hkw
    have hsd : sectionDeriv (fun z => (plane.map z).2) s' (w : OnePoint ℂ) =
        D.comp (a • ContinuousLinearMap.id ℝ ℂ) := by
      have e : (fun z' : OnePoint ℂ => tangentCoordChange (𝓡 3) (plane.map z').2
          (plane.map (w : OnePoint ℂ)).2 (plane.map z').2 (s' z')) = s' := by
        funext z'
        simp [tangentCoordChange]
      rw [sectionDeriv, e]
      exact (StandardTube.hasMFDerivAt_of_coe hd).mfderiv
    rw [zeroSign, zeroSign, hsd, hsec, ← hD]
    show ((SignType.sign (Manifold.extDeriv (𝓡 3) form (discMap w)
      ![D (a * 1), D (a * Complex.I)]) : SignType) : ℤ) = _
    rw [show discMap w = (u.map (k w)).2 by rw [hmap]; rfl, extDeriv_mul, sign_mul,
      sign_pos (Complex.normSq_pos.2 ha), one_mul]
  have hZk : (Z : Set u.Domain) ⊆ range k := fun z hz => by
    rw [hran]
    rw [hZ] at hz
    exact hz.1
  let Z' : Finset (OnePoint ℂ) := (Z.preimage k hinj.injOn).image (↑)
  refine ⟨isFramedSurface_plane hF hker hne, s', (↑) '' (k ⁻¹' K),
    (hkK K hK hKi).image OnePoint.continuous_coe, ?_, ?_, ?_, ?_, Z', ?_, ?_, ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact coe_mem_interior w
  · refine (hs.comp hkb hmk).congr fun x hx => ?_
    obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
    show (⟨(planeFun w).2, _⟩ : TangentBundle (𝓡 3) Space3) = ⟨(u.map (k w)).2, _⟩
    rw [hmap]
    rfl
  · intro x hx
    obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
    show form (planeFun w).2 (fun _ => s (k w)) = 0
    rw [← hmap]
    exact hsker _ (hki w)
  · rintro x ⟨hx, hxK⟩
    obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
    show s (k w) = F (planeFun w).2
    rw [hout (k w) ⟨hki w, fun e => hxK ⟨w, e, rfl⟩⟩, hmap]
  · ext x
    simp only [Z', Finset.coe_image, Finset.coe_preimage, hZ, mem_image, mem_preimage,
      mem_ofPred_eq]
    constructor
    · rintro ⟨w, ⟨-, h0⟩, rfl⟩
      exact ⟨coe_mem_interior w, h0⟩
    · rintro ⟨hx, h0⟩
      obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
      exact ⟨w, ⟨hki w, h0⟩, rfl⟩
  · intro x hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    rw [hsgn]
    exact hsign _ (Finset.mem_preimage.1 hw)
  · rw [Finset.sum_image OnePoint.coe_injective.injOn, ← hsum,
      Finset.sum_congr rfl fun w _ => hsgn w]
    exact Finset.sum_preimage k Z hinj.injOn (fun z => zeroSign form (fun z' => (u.map z').2) s z)
      fun z hz hn => absurd (hZk hz) hn

/-- The differential of a map of the plane pulled back by the coordinate. -/
theorem pairDeriv_comp {k : ℂ → u.Domain} {g : u.Domain → ℝ × Space3} {w a : ℂ}
    (hk : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k w (a • ContinuousLinearMap.id ℝ ℂ))
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (g z).1) (k w) ∧
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (g z).2) (k w)) (v : ℂ) :
    pairDeriv (fun x => g (k (back x))) (w : OnePoint ℂ) v = pairDeriv g (k w) (a * v) :=
  Prod.ext
    (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (StandardTube.hasMFDerivAt_of_coe
      (g := fun x => (g (k (back x))).1) (hg.1.hasMFDerivAt.comp w hk)).mfderiv)
    (congrArg (fun L : ℂ →L[ℝ] Space3 => L v) (StandardTube.hasMFDerivAt_of_coe
      (g := fun x => (g (k (back x))).2) (hg.2.hasMFDerivAt.comp w hk)).mfderiv)

theorem pairDeriv_linear {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] (g : D → ℝ × Space3)
    (z : D) (r t : ℝ) (x y : ℂ) :
    pairDeriv g z (r • x + t • y) = r • pairDeriv g z x + t • pairDeriv g z y := by
  unfold pairDeriv
  generalize (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z' => (g z').1) z) = A
  generalize (show ℂ →L[ℝ] Space3 from mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun z' => (g z').2) z) = B
  simp [-Complex.real_smul]

/-- Multiplications before the two pairs of vectors scale the volume by positive numbers. -/
theorem volume_mul (p : Space3) {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D]
    [TopologicalSpace D'] [ChartedSpace ℂ D'] (g : D → ℝ × Space3) (g' : D' → ℝ × Space3)
    (z : D) (z' : D') (a b : ℂ) :
    volume form p ![pairDeriv g z (a * 1), pairDeriv g z (a * Complex.I),
        pairDeriv g' z' (b * 1), pairDeriv g' z' (b * Complex.I)] =
      (Complex.normSq a * Complex.normSq b) * volume form p ![pairDeriv g z 1,
        pairDeriv g z Complex.I, pairDeriv g' z' 1, pairDeriv g' z' Complex.I] := by
  obtain ⟨a1, a2⟩ := apply_mul (L := pairDeriv g z) (pairDeriv_linear g z) a
  obtain ⟨b1, b2⟩ := apply_mul (L := pairDeriv g' z') (pairDeriv_linear g' z') b
  rw [a1, a2, b1, b2, volume_form, volume_form]
  simp [triple, Complex.normSq_apply]
  ring

/-- Pulled back by the coordinate an intersection keeps its sign. -/
theorem intersectionSign_coordinate {k : ℂ → u.Domain} (hki : ∀ w, k w ∈ u.interior)
    (hdk : ∀ w, ∃ c : ℂ, c ≠ 0 ∧
      HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k w (c • ContinuousLinearMap.id ℝ ℂ))
    (hmap : ∀ w, u.map (k w) = planeFun w) [T1Space u.Domain] {g : u.Domain → ℝ × Space3}
    (husm : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g u.interior) (r : ℂ × ℂ) :
    intersectionSign form plane.map (fun x => g (k (back x))) (r.1 : OnePoint ℂ)
        (r.2 : OnePoint ℂ) =
      intersectionSign form u.map g (k r.1) (k r.2) := by
  have hdiff : ∀ {f : u.Domain → ℝ × Space3},
      ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f u.interior → ∀ w,
        MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun z => (f z).1) (k w) ∧
          MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 3) (fun z => (f z).2) (k w) := fun {f} hf w =>
    ⟨((contMDiff_fst.comp_contMDiffOn hf).contMDiffAt
        (isOpen_interior.mem_nhds (hki w))).mdifferentiableAt (by simp),
      ((contMDiff_snd.comp_contMDiffOn hf).contMDiffAt
        (isOpen_interior.mem_nhds (hki w))).mdifferentiableAt (by simp)⟩
  obtain ⟨a, ha, hka⟩ := hdk r.1
  obtain ⟨b, hb, hkb'⟩ := hdk r.2
  have hpl : ∀ v, pairDeriv plane.map (r.1 : OnePoint ℂ) v = pairDeriv u.map (k r.1) (a * v) := by
    intro v
    refine Eq.trans ?_ (pairDeriv_comp (g := u.map) hka (hdiff husm _) v)
    have he : ∀ᶠ x in 𝓝 (r.1 : OnePoint ℂ), plane.map x = u.map (k (back x)) :=
      Filter.eventually_of_mem ((isOpen_interior (u := plane)).mem_nhds (coe_mem_interior r.1))
        fun x hx => by
          obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
          exact (hmap w).symm
    refine Prod.ext ?_ ?_
    · exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) (Filter.EventuallyEq.mfderiv_eq
        (he.mono fun x hx => congrArg Prod.fst hx))
    · exact congrArg (fun L : ℂ →L[ℝ] Space3 => L v) (Filter.EventuallyEq.mfderiv_eq
        (he.mono fun x hx => congrArg Prod.snd hx))
  rw [intersectionSign, intersectionSign, hpl, hpl, pairDeriv_comp hkb' (hdiff hg _),
    pairDeriv_comp hkb' (hdiff hg _)]
  rw [show (plane.map (r.1 : OnePoint ℂ)).2 = (u.map (k r.1)).2 from
    congrArg Prod.snd (hmap r.1).symm]
  rw [volume_mul, sign_mul, sign_mul, sign_pos (Complex.normSq_pos.2 ha),
    sign_pos (Complex.normSq_pos.2 hb), one_mul, one_mul]

/-- A sum over the preimage of a finite set under one injection, moved along another. -/
theorem sum_image_preimage {A B C : Type*} [DecidableEq C] {k : A → B} {e : A → C}
    (hk : Function.Injective k) (he : Function.Injective e) (f : B → ℤ) (f' : C → ℤ)
    (hf : ∀ a, f' (e a) = f (k a)) {S : Finset B} (hS : ∀ b ∈ S, b ∈ range k) :
    ∑ c ∈ (S.preimage k hk.injOn).image e, f' c = ∑ b ∈ S, f b := by
  rw [Finset.sum_image he.injOn, Finset.sum_congr rfl fun a _ => hf a]
  exact Finset.sum_preimage k S hk.injOn f fun b hb hn => absurd (hS b hb) hn

/-- The relative self-intersection number of a curve with the image of the plane is one of the
plane. -/
theorem hasRelativeIntersection_plane_of_curve {F : Space3 → Space3} (hF : ContDiff ℝ ∞ F)
    (hker : ∀ p, form p (fun _ => F p) = 0)
    (hne : ∀ p : Space3, radiusSq p = 1 → p 2 = 0 → F p ≠ 0) (hu : u.IsCurve form structureMap)
    (him : u.image = range planeFun) (hpos : ∀ p ∈ u.punctures, ∃ C m, u.IsEnd form p 1 C m)
    {q : ℤ} (h : HasRelativeIntersection form F u u q) :
    HasRelativeIntersection form F plane plane q := by
  classical
  obtain ⟨k, hran, hinj, hk, hkK, hmap, hdk⟩ := exists_inverse_coordinate hu him hpos
  obtain ⟨-, hT2, -, -, husm, -⟩ := id hu
  obtain ⟨-, -, P, hP, hP0, hP', hev⟩ := h
  refine ⟨isFramedSurface_plane hF hker hne, isFramedSurface_plane hF hker hne, P, hP, hP0, hP',
    hev.mono fun ε ⟨g, S, ⟨hg, K, H, hK, hKi, hHc, hH, hout⟩, hS, hsign, hsum⟩ => ?_⟩
  have hki : ∀ w, k w ∈ u.interior := fun w => hran ▸ mem_range_self w
  have hmk : MapsTo (fun x => k (back x)) plane.interior u.interior := fun x _ => hki _
  have hkb := hk.comp_contMDiffOn contMDiffOn_back
  let g' : OnePoint ℂ → ℝ × Space3 := fun x => g (k (back x))
  have hsgn := intersectionSign_coordinate hki hdk hmap husm hg
  have hinj2 : Function.Injective (Prod.map k k) := hinj.prodMap hinj
  have hcoe : Function.Injective (Prod.map ((↑) : ℂ → OnePoint ℂ) ((↑) : ℂ → OnePoint ℂ)) :=
    OnePoint.coe_injective.prodMap OnePoint.coe_injective
  refine ⟨g', (S.preimage (Prod.map k k) hinj2.injOn).image (Prod.map (↑) (↑)),
    ⟨hg.comp hkb hmk, (↑) '' (k ⁻¹' K), fun t x => H t (k (back x)),
      (hkK K hK hKi).image OnePoint.continuous_coe, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨w, -, rfl⟩
    exact coe_mem_interior w
  · exact hHc.comp (continuousOn_fst.prodMk (hkb.continuousOn.comp continuousOn_snd
      fun r hr => hr.2)) fun r hr => ⟨hr.1, hki _⟩
  · intro x hx
    obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
    obtain ⟨h0, h1⟩ := hH (k w) (hki w)
    refine ⟨?_, h1⟩
    show H 0 (k w) = _
    rw [h0, hmap]
    rfl
  · rintro t ht x ⟨hx, hxK⟩
    obtain ⟨w, rfl⟩ := mem_interior_iff.1 hx
    show H t (k w) = _
    rw [hout t ht (k w) ⟨hki w, fun e => hxK ⟨w, e, rfl⟩⟩, hmap]
    rfl
  · ext ⟨x, y⟩
    simp only [Finset.coe_image, Finset.coe_preimage, hS, mem_image, mem_preimage]
    constructor
    · rintro ⟨⟨a, b⟩, ⟨-, e⟩, he⟩
      simp only [Prod.map_apply, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨⟨coe_mem_interior a, coe_mem_interior b⟩, (hmap a).symm.trans e⟩
    · rintro ⟨⟨hx, hy⟩, e⟩
      obtain ⟨a, rfl⟩ := mem_interior_iff.1 hx
      obtain ⟨b, rfl⟩ := mem_interior_iff.1 hy
      exact ⟨(a, b), ⟨⟨hki a, hki b⟩, (hmap a).trans e⟩, rfl⟩
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
    rw [Prod.map_fst, Prod.map_snd, hsgn]
    have hp' : Prod.map k k p ∈ S := Finset.mem_preimage.1 hp
    have h1 := hsign (Prod.map k k p) hp'
    rw [Prod.map_fst, Prod.map_snd] at h1
    exact h1
  · refine (sum_image_preimage hinj2 hcoe (fun r => intersectionSign form u.map g r.1 r.2) _
      hsgn fun r hr => ?_).trans hsum
    rw [← Finset.mem_coe, hS] at hr
    rw [← hran] at hr
    obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, -⟩ := hr
    exact ⟨(a, b), Prod.ext ha hb⟩

end EmbeddedContact.Hyperboloid

end
