import Canon.Lemmas.CobordismProgram.StrictLifts.GaussMap
import Canon.Lemmas.FurtherTheorems.TangentialFibration.JoinedPlanes

/-!
# Bundle maps to `θ*γ_d` deform to lifts of the Gauss map

Let `θ : X → BO(d)` have the homotopy lifting property.  At each point of a smooth family of
submanifolds a bundle map to `θ*γ_d` is an isomorphism from the vertical tangent space to the plane
of a point of `X`.  These two planes of `ℝ^∞` are joined by a path, along which the point of `X` is
lifted.  At the end of the path there is a lift of the Gauss map.

## Main definitions

* `CobordismProgram.StrictLifts.PathLifting θ`: continuous lifts of the paths of planes.
* `CobordismProgram.StrictLifts.deform`: the deformation of the bundle maps of a smooth family.
-/

open Bundle HigherBord FurtherTheorems.TangentialFibration Module TopCat
open scoped unitInterval

noncomputable section

namespace CobordismProgram.StrictLifts

variable {r k l d : ℕ} {X : Type} [TopologicalSpace X] {θ : C(X, infiniteGrassmannian d)}

/-- Continuous lifts through `θ` of the paths of planes that start at the plane of a point. -/
structure PathLifting (θ : C(X, infiniteGrassmannian d)) where
  /-- The lifts, with given starts. -/
  lift : C({y : X × C(I, infiniteGrassmannian d) // y.2 0 = θ y.1} × I, X)
  lift_zero : ∀ y, lift (y, 0) = y.1.1
  comp_lift : ∀ y t, θ (lift (y, t)) = y.1.2 t

/-- The deformation of the bundle map with the graph `G`.  Between the vertical tangent space at a
point and its image lie the planes of the combinations, with weight `c`, of the vectors with their
images; the bundle map goes to the plane at time `u`, over the lift of the path of planes. -/
def deform (Λ : PathLifting θ) (c u : ExtSimplex l → I)
    (G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)) :
    Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l) :=
  {z | ∃ (w : ℕ →₀ ℝ) (e : _) (y : _), ⇑w = place z.1.2 ∧ (z.1, e) ∈ G ∧ y.1.1 = e.proj ∧
    (∀ t : I, ((y.1.2 t).1 : Set (ℕ →₀ ℝ)) = {v | ∃ (w' : ℕ →₀ ℝ) (a : _) (e' : _), ⇑w' = place a ∧
      ((z.1.1, a), e') ∈ G ∧ blend (1 - t) (c z.1.1.2.2 * (t * (1 - t))) w'
        (TangentialFibre.vec e'.snd) = v}) ∧
    z.2.proj = Λ.lift (y, u z.1.1.2.2) ∧ TangentialFibre.vec z.2.snd =
      blend (1 - u z.1.1.2.2) (c z.1.1.2.2 * (u z.1.1.2.2 * (1 - u z.1.1.2.2))) w
        (TangentialFibre.vec e.snd)}

attribute [local instance] finiteSequenceTopology

/-- Combinations of continuous vectors are continuous. -/
theorem continuous_blend {Y : Type*} [TopologicalSpace Y] {t s : Y → ℝ} {w v : Y → ℕ →₀ ℝ}
    (ht : Continuous t) (hs : Continuous s) (hw : Continuous w) (hv : Continuous v) :
    Continuous fun y ↦ blend (t y) (s y) (w y) (v y) :=
  have := IsModuleTopology.topologicalAddGroup ℝ (ℕ →₀ ℝ)
  (((continuous_const.sub ht).smul hw).add (ht.smul hv)).add (hs.smul
    (((IsModuleTopology.continuous_of_linearMap toOdd).comp hw).add
      ((IsModuleTopology.continuous_of_linearMap toEven).comp hv)))

/-- Points of `θ*γ_d` with the same point of `X` and the same vector agree. -/
theorem ext_total {e e' : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)}
    (h : e.proj = e'.proj) (h' : TangentialFibre.vec e.snd = TangentialFibre.vec e'.snd) :
    e = e' := by
  obtain ⟨x, v⟩ := e
  obtain ⟨x', v'⟩ := e'
  obtain rfl : x = x' := h
  exact congrArg _ (TangentialFibre.vec_injective h')

/-- Planes with isomorphisms from one plane that give the same vectors agree. -/
theorem eq_of_coe_eq {W P V : infiniteGrassmannian d} (m : W.1 ≃ₗ[ℝ] P.1) (L : W.1 ≃ₗ[ℝ] V.1)
    (h : ∀ w, (m w : ℕ →₀ ℝ) = L w) : P = V := by
  refine Subtype.ext (Submodule.ext fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩)
  · obtain ⟨w, hw⟩ := m.surjective ⟨v, hv⟩
    have e : v = L w := (congrArg Subtype.val hw).symm.trans (h w)
    exact e ▸ (L w).2
  · obtain ⟨w, hw⟩ := L.surjective ⟨v, hv⟩
    have e : v = m w := (congrArg Subtype.val hw).symm.trans (h w).symm
    exact e ▸ (m w).2

variable {Ω : Set ((Fin k → ℝ) × ExtSimplex l)} {M : Set (Total r k l)}
  {f : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ)}

/-- **The deformation of one bundle map.** -/
theorem exists_bundleGraph_eq_deform (Λ : PathLifting θ) {c u : ExtSimplex l → I}
    (hc : Continuous c) (hu : Continuous u) (hM : IsFamily d Ω M)
    (hf : IsBundleMap (EuclideanSpace ℝ (Fin d)) M f) (h : (∀ s, c s ≠ 0) ∨
      ∀ q, TangentialFibre.vec (f q).snd = placeFinite r k q.1.2) :
    ∃ f' : verticalBundle M → TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ),
      IsBundleMap (EuclideanSpace ℝ (Fin d)) M f' ∧
        bundleGraph f' = deform Λ c u (bundleGraph f) := by
  obtain ⟨b, L, hL, hLc⟩ := hM.exists_equiv hf
  obtain ⟨P, m, hm, -⟩ := exists_blend (Y := M × I) (W := fun y ↦ hM.gaussMap y.1)
    (V := fun y ↦ θ (b y.1)) (by fun_prop) (by fun_prop) (fun y ↦ L y.1)
    (fun m n ↦ (hLc m n).comp continuous_fst) (t := fun y ↦ 1 - y.2)
    (s := fun y ↦ c y.1.1.2.2 * (y.2 * (1 - y.2))) (by fun_prop) (by fun_prop) fun y ↦
      (ne_or_eq _ _).imp_right fun h₀ ↦ ⟨h₀, by
        rcases mul_eq_zero.1 h₀ with h₁ | h₁
        · refine .inr (.inr ?_)
          rintro ⟨_, v, hv, rfl⟩
          exact (hL y.1 v hv).2.symm.trans (h.resolve_left (fun h' ↦ h' _ (Subtype.ext h₁)) _)
        · rcases mul_eq_zero.1 h₁ with h₂ | h₂
          · exact .inr (.inl (by rw [h₂, sub_zero]))
          · exact .inl h₂⟩
  have h₀ : ∀ x, P.curry x 0 = θ (b x) := fun x ↦ eq_of_coe_eq (m (x, 0)) (L x) fun w ↦
    (hm (x, 0) w).trans (by simp [blend])
  let γ (x : M) : {y : X × C(I, infiniteGrassmannian d) // y.2 0 = θ y.1} :=
    ⟨(b x, P.curry x), h₀ x⟩
  have hγ : Continuous γ := (b.continuous.prodMk P.curry.continuous).subtype_mk _
  let u' (x : M) : I := u x.1.2.2
  have hu' : Continuous u' := hu.comp (by fun_prop)
  let b' (x : M) : X := Λ.lift (γ x, u' x)
  have hb' : Continuous b' := Λ.lift.continuous.comp (hγ.prodMk hu')
  let e (x : M) := Submodule.equivMapOfInjective _ (placeFinite_injective r k) (verticalSpace M x.1)
  let m' (x : M) : verticalSpace M x.1 ≃ₗ[ℝ] (θ (b' x)).1 := (e x).trans ((m (x, u' x)).trans
    (.ofEq _ _ (congrArg Subtype.val (Λ.comp_lift (γ x) (u' x)).symm)))
  let f' (q : verticalBundle M) : TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) :=
    ⟨b' ⟨q.1.1, q.2.1⟩, m' ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩⟩
  have hf' : ∀ q : verticalBundle M, TangentialFibre.vec (f' q).snd = blend (1 - u q.1.1.2.2)
      (c q.1.1.2.2 * (u q.1.1.2.2 * (1 - u q.1.1.2.2))) (placeFinite r k q.1.2)
        (TangentialFibre.vec (f q).snd) := fun q ↦ by
    rw [(hL ⟨q.1.1, q.2.1⟩ q.1.2 q.2.2).2]
    exact hm (⟨q.1.1, q.2.1⟩, _) _
  have hP : ∀ (x : M) (t : I), ((P (x, t)).1 : Set (ℕ →₀ ℝ)) = {v | ∃ (w' : ℕ →₀ ℝ) (a : _)
      (e' : _), ⇑w' = place a ∧ ((x.1.toInf, a), e') ∈ bundleGraph f ∧
        blend (1 - t) (c x.1.2.2 * (t * (1 - t))) w' (TangentialFibre.vec e'.snd) = v} := by
    rintro ⟨x, hx⟩ t
    ext v
    constructor
    · intro hv
      obtain ⟨⟨_, a, ha, rfl⟩, hw⟩ := (m (⟨x, hx⟩, t)).surjective ⟨v, hv⟩
      refine ⟨placeFinite r k a, _, _, rfl, ⟨⟨(x, a), hx, ha⟩, rfl⟩, ?_⟩
      rw [(hL ⟨x, hx⟩ a ha).2]
      exact (hm (⟨x, hx⟩, t) _).symm.trans (congrArg Subtype.val hw)
    · rintro ⟨w', a, e', hw', ⟨⟨⟨x', v'⟩, hx', hv'⟩, hq⟩, rfl⟩
      obtain rfl : x' = x := Total.toInf_injective (congrArg (fun z ↦ z.1.1) hq)
      obtain rfl : _ = a := congrArg (fun z ↦ z.1.2) hq
      obtain rfl : _ = e' := congrArg Prod.snd hq
      obtain rfl : w' = placeFinite r k v' := DFunLike.coe_injective hw'
      rw [(hL ⟨x', hx⟩ v' hv').2]
      exact hm (⟨x', hx⟩, t) _ ▸ (m (⟨x', hx⟩, t) _).2
  refine ⟨f', ⟨continuous_induced_rng.2 ?_, fun x ↦ ⟨b' x, m' x, fun v ↦ rfl⟩⟩, ?_⟩
  · have := IsModuleTopology.topologicalAddGroup ℝ (ℕ →₀ ℝ)
    have hfc := (continuous_induced_dom (f := TangentialFibre.incl)).comp hf.1
    have hq : Continuous fun q : verticalBundle M ↦ (⟨q.1.1, q.2.1⟩ : M) :=
      Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _
    have hs : Continuous fun q : verticalBundle M ↦ q.1.1.2.2 := by fun_prop
    have hw : Continuous fun q : verticalBundle M ↦ placeFinite r k q.1.2 :=
      (LinearMap.continuous_of_finiteDimensional _).comp
        (continuous_snd.comp continuous_subtype_val)
    have hv : Continuous fun q ↦ TangentialFibre.vec (f q).snd :=
      continuous_of_mem (F := fun q ↦ θ (f q).proj) (θ.continuous.comp (continuous_fst.comp hfc))
        (fun n ↦ (continuous_apply n).comp (continuous_snd.comp hfc))
        fun q ↦ TangentialFibre.vec_mem _
    refine (hb'.comp hq).prodMk (continuous_pi fun n ↦ ?_)
    refine ((IsModuleTopology.continuous_of_linearMap (Finsupp.lapply n : (ℕ →₀ ℝ) →ₗ[ℝ] ℝ)).comp
      (continuous_blend (t := fun q : verticalBundle M ↦ 1 - u q.1.1.2.2)
        (s := fun q : verticalBundle M ↦ c q.1.1.2.2 * (u q.1.1.2.2 * (1 - u q.1.1.2.2)))
        (by fun_prop) (by fun_prop) hw hv)).congr fun q ↦ ?_
    exact congrArg (fun w : ℕ →₀ ℝ ↦ w n) (hf' q).symm
  · ext ⟨z₁, z₂⟩
    constructor
    · rintro ⟨q, hq⟩
      obtain rfl : _ = z₁ := congrArg Prod.fst hq
      obtain rfl : _ = z₂ := congrArg Prod.snd hq
      exact ⟨placeFinite r k q.1.2, f q, γ ⟨q.1.1, q.2.1⟩, rfl, ⟨q, rfl⟩,
        (hL ⟨q.1.1, q.2.1⟩ q.1.2 q.2.2).1.symm, hP ⟨q.1.1, q.2.1⟩, rfl, hf' q⟩
    · rintro ⟨w, e, y, hw, ⟨q, hq⟩, hy, hyP, hz, hzv⟩
      obtain rfl : _ = z₁ := congrArg Prod.fst hq
      obtain rfl : _ = e := congrArg Prod.snd hq
      obtain rfl : w = placeFinite r k q.1.2 := DFunLike.coe_injective hw
      obtain rfl : y = γ ⟨q.1.1, q.2.1⟩ := Subtype.ext (Prod.ext
        (hy.trans (hL ⟨q.1.1, q.2.1⟩ q.1.2 q.2.2).1) (ContinuousMap.ext fun t ↦ Subtype.ext
          (SetLike.coe_injective ((hyP t).trans (hP ⟨q.1.1, q.2.1⟩ t).symm))))
      exact ⟨q, Prod.ext rfl (ext_total hz.symm ((hf' q).trans hzv.symm))⟩

variable {Λ : PathLifting θ} {c u : ExtSimplex l → I}
  {G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l)}

/-- The deformation commutes with restriction to a set of parameters. -/
theorem deform_inter (U : Set (ExtSimplex l)) :
    deform Λ c u (G ∩ {z | z.1.1.2.2 ∈ U}) = deform Λ c u G ∩ {z | z.1.1.2.2 ∈ U} := by
  ext z
  constructor
  · rintro ⟨w, e, y, hw, ⟨he, hU⟩, hy, hP, hz⟩
    have hU' : z.1.1.2.2 ∈ U := hU
    exact ⟨⟨w, e, y, hw, he, hy, fun t ↦ (hP t).trans (by simp [hU']), hz⟩, hU⟩
  · rintro ⟨⟨w, e, y, hw, he, hy, hP, hz⟩, hU⟩
    have hU' : z.1.1.2.2 ∈ U := hU
    exact ⟨w, e, y, hw, ⟨he, hU⟩, hy, fun t ↦ (hP t).trans (by simp [hU']), hz⟩

/-- **Bundle maps deform.**  The deformation of a structured family, with positive weight or of a
lift of the Gauss map, is a structured family. -/
theorem isStructuredFamily_deform (Λ : PathLifting θ) (hc : Continuous c) (hu : Continuous u)
    {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω G)
    (h : (∀ s, c s ≠ 0) ∨ IsLift G) :
    IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω (deform Λ c u G) :=
  fun s ↦ by
    obtain ⟨U, hU, hs, r, M, f, hM, hf, hfG⟩ := hG s
    obtain ⟨f', hf', e⟩ := exists_bundleGraph_eq_deform Λ hc hu hM hf (h.imp_right fun h q ↦
      DFunLike.coe_injective (h _ (hfG.subset ⟨q, rfl⟩).1))
    exact ⟨U, hU, hs, r, M, f', hM, hf', by rw [e, hfG, deform_inter]⟩

/-- The deformation does not change the submanifolds. -/
theorem image_deform (hc : Continuous c) (hu : Continuous u)
    {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω G)
    (h : (∀ s, c s ≠ 0) ∨ IsLift G) :
    (fun z ↦ z.1.1) '' deform Λ c u G = (fun z ↦ z.1.1) '' G := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, ⟨w, e, y, hw, he, hz⟩, rfl⟩
    exact ⟨_, he, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨U, hU, hs, r, M, f, hM, hf, hfG⟩ := hG z.1.1.2.2
    obtain ⟨f', hf', e⟩ := exists_bundleGraph_eq_deform Λ hc hu hM hf
      (h.imp_right fun h q ↦ DFunLike.coe_injective (h _ (hfG.subset ⟨q, rfl⟩).1))
    obtain ⟨q, rfl⟩ := hfG.superset ⟨hz, hs⟩
    rw [hfG, deform_inter] at e
    exact ⟨_, (e.subset ⟨q, rfl⟩).1, rfl⟩

/-- At time zero the deformation has not changed the bundle map. -/
theorem deform_zero (hc : Continuous c) {Ω : Set ((Fin k → ℝ) × ExtSimplex l)}
    (hG : IsStructuredFamily (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) d Ω G)
    (h : (∀ s, c s ≠ 0) ∨ IsLift G) : deform Λ c (fun _ ↦ 0) G = G := by
  have hle : ∀ G : Set (GraphInf (EuclideanSpace ℝ (Fin d)) (TangentialFibre θ) k l),
      deform Λ c (fun _ ↦ 0) G ⊆ G := by
    rintro G ⟨z, z'⟩ ⟨w, e, y, hw, he, hy, hP, hz, hz'⟩
    obtain rfl : z' = e := ext_total (hz.trans ((Λ.lift_zero y).trans hy))
      (hz'.trans (by simp [blend]))
    exact he
  refine (hle G).antisymm fun z hz ↦ ?_
  obtain ⟨U, hU, hs, r, M, f, hM, hf, hfG⟩ := hG z.1.1.2.2
  obtain ⟨f', hf', e⟩ := exists_bundleGraph_eq_deform Λ hc continuous_const hM hf
    (h.imp_right fun h q ↦ DFunLike.coe_injective (h _ (hfG.subset ⟨q, rfl⟩).1))
  obtain ⟨q, rfl⟩ := hfG.superset ⟨hz, hs⟩
  have hq : f q = f' q := bundleGraph_apply (hle _ (e ▸ ⟨q, rfl⟩))
  have h' : ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), f q) ∈ deform Λ c (fun _ ↦ 0)
      (G ∩ {z | z.1.1.2.2 ∈ U}) := by
    rw [← hfG, ← e, hq]
    exact ⟨q, rfl⟩
  rw [deform_inter] at h'
  exact h'.1

/-- At time one there is a lift of the Gauss map. -/
theorem isLift_deform_one : IsLift (deform Λ c (fun _ ↦ 1) G) := by
  rintro z ⟨w, e, y, hw, -, -, -, -, hz⟩
  rw [hz, ← hw]
  simp [blend]

/-- The deformation of a lift of the Gauss map by lifts of constant paths is one. -/
theorem IsLift.deform (hG : IsLift G) (h : ∀ s, (c s : ℝ) * (u s * (1 - u s)) = 0) :
    IsLift (deform Λ c u G) := by
  rintro z ⟨w, e, y, hw, he, -, -, -, hz⟩
  obtain rfl : w = TangentialFibre.vec e.snd := DFunLike.coe_injective (hw.trans (hG _ he).symm)
  rw [hz, h, ← hw]
  simp [blend, ← add_smul]

/-- The deformation commutes with maps of extended simplices. -/
theorem preimage_deform {m : ℕ} (f : Fin (m + 1) → Fin (l + 1)) :
    GraphInf.map f ⁻¹' deform Λ c u G = deform Λ (c ∘ ExtSimplex.map f) (u ∘ ExtSimplex.map f)
      (GraphInf.map f ⁻¹' G) :=
  rfl

end CobordismProgram.StrictLifts
