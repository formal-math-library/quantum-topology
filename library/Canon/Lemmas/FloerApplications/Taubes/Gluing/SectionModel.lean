/-
Normal sections along finitely many immersed curves as functions on the union of the curves.
-/
import Canon.Lemmas.FloerApplications.Taubes.Gluing.SumCurve
import Canon.Lemmas.FloerApplications.Taubes.Frames.FrameSections
import Canon.Lemmas.FloerApplications.Taubes.Regularity.FramedCurves
import Canon.Lemmas.FloerApplications.Taubes.Signs.CommonFrame
import Canon.Lemmas.FloerApplications.Taubes.Signs.Readings
import Canon.Lemmas.FloerApplications.Taubes.Surface.Index
import Canon.Lemmas.FloerApplications.Taubes.Surface.PartlyComplex

/-!
# Normal sections as functions on the union of the curves

Finitely many immersed holomorphic curves have frames of their normal bundles and vector fields
without zeros.  In these the normal operator of all the curves acts on functions on their union.
At the ends the frames are those of the orientation data, up to turns.

## Main definitions

* `FarFloer.Taubes.SectionModel d lab e`: such frames and vector fields.
* `FarFloer.Taubes.SectionModel.operator`: the deformed normal operator on functions.

## Main results

* `FarFloer.Taubes.nonempty_sectionModel`: they exist.
* `FarFloer.Taubes.SectionModel.normalOperator_toSection_and`: the hypothesis on the operators for
  readings of borders, as in `FarFloer.Taubes.IsReading.isFraming`.
-/

universe u

open EmbeddedContact Filter Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ι : Type*} {u : ι → Parametrisation M} {n : ℕ}

/-- The normal sections and the forms of type `(0,1)` along the curves as functions on their union:
frames of the normal planes and a vector field, with the potential of the normal operator. -/
structure SectionModel (d : OrientationData α J) (lab : EndLabels u) (e : Fin n ≃ ι) where
  /-- The turns of the vector field at the punctures. -/
  fieldTurns : (sumCurve e u).Domain → ℤ
  /-- The vector field. -/
  field : (sumCurve e u).Domain → ℂ
  /-- The turns of the frames at the punctures. -/
  turns : (k : ι) → (u k).Domain → ℤ
  /-- The frames of the normal planes. -/
  frame : (k : ι) → (u k).Domain → ℝ × Space
  /-- The potential of the normal operator. -/
  potential : (sumCurve e u).Domain → ℂ →L[ℝ] ℂ
  /-- The limits of the potential. -/
  limit : (sumCurve e u).Domain → ℝ → ℂ →L[ℝ] ℂ
  /-- Functions as sections. -/
  toSection : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] SectionAlong u
  /-- Functions as forms of type `(0,1)`. -/
  toForm : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] FormAlong u
  isSurfaceField : IsSurfaceField (sumCurve e u) (onSum e lab.sign) fieldTurns field
  isSurfacePotential :
    IsSurfacePotential (sumCurve e u) (onSum e lab.sign) fieldTurns potential limit
  frame_ne_zero (k : ι) (z : (u k).Domain) : z ∈ (u k).interior → frame k z ≠ 0
  frame_eq (k : ι) (p : (u k).Domain) : p ∈ (u k).punctures → ∀ᶠ z in 𝓝[≠] p,
    frame k z = complexLine α J ((u k).map z).2
      (normalPart α J (u k) z (0, d.frame (lab.orbit k p) ((u k).map z).2))
        (endTurn (u k) p (lab.sign k p) (turns k p) z)
  limit_eq (i : Fin n) (p : (u (e i)).Domain) : p ∈ (u (e i)).punctures → ∀ φ, IsReebFlow α φ →
    ∀ x ∈ d.start (lab.orbit (e i) p), limit ⟨i, p⟩ = turnedLoop (turns (e i) p) fun t =>
      asymptoticPotential α J (d.frame (lab.orbit (e i) p)) φ x
        (lab.cover (e i) p * d.period (lab.orbit (e i) p)) (t + lab.turn (e i) p)
  toSection_apply (f : (sumCurve e u).Domain → ℂ) (i : Fin n) (z : (u (e i)).Domain) :
    toSection f (e i) z = complexLine α J ((u (e i)).map z).2 (frame (e i) z) (f ⟨i, z⟩)
  toForm_apply (f : (sumCurve e u).Domain → ℂ) (i : Fin n) (z : (u (e i)).Domain) :
    z ∈ (u (e i)).interior → toForm f (e i) z (field ⟨i, z⟩) =
      complexLine α J ((u (e i)).map z).2 (frame (e i) z) (f ⟨i, z⟩)
  isIdentification : IsIdentification toSection toForm (surfaceSpace (sumCurve e u)
    (onSum e lab.sign)) (surfaceSpace (sumCurve e u) (onSum e lab.sign))
      (surfaceForms (sumCurve e u)) (normalSections α J u) (normalTargets α J u) (normalForms u)
  normalOperator_toSection (b : (k : ι) → (u k).Domain → ℝ) (f : (sumCurve e u).Domain → ℂ) :
    f ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign) → normalOperator α J u b (toSection f) =
      toForm (surfaceOperator (sumCurve e u) field (fun z => potential z -
        (onSum e b z / 2) • (potential z + mulI.comp ((potential z).comp mulI))) f)

namespace SectionModel

variable {d : OrientationData α J} {lab : EndLabels u} {e : Fin n ≃ ι} (S : SectionModel d lab e)
  {b : (k : ι) → (u k).Domain → ℝ} {f g : (sumCurve e u).Domain → ℂ}

/-- The normal operator deformed by `b`, on functions. -/
def operator (b : (k : ι) → (u k).Domain → ℝ) :
    ((sumCurve e u).Domain → ℂ) → (sumCurve e u).Domain → ℂ :=
  surfaceOperator (sumCurve e u) S.field fun z => partlyComplex (onSum e b z) (S.potential z)

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

/-- A function that is zero at the punctures is determined by its form. -/
theorem eq_of_toForm_eq (hf : ∀ p ∈ (sumCurve e u).punctures, f p = g p)
    (h : S.toForm f = S.toForm g) : f = g := by
  funext ⟨i, z⟩
  by_cases hz : toSum e u i z ∈ (sumCurve e u).punctures
  · exact hf _ hz
  have hz' : z ∈ (u (e i)).interior := toSum_mem_interior.1 hz
  have h1 (f : (sumCurve e u).Domain → ℂ) :
      quotientMap α J ((u (e i)).map z).2 (S.frame (e i) z) (S.toForm f (e i) z (S.field ⟨i, z⟩)) =
        f ⟨i, z⟩ := by
    rw [S.toForm_apply f i z hz', quotientMap_complexLine hα hJ,
      quotientMap_self hα hJ _ (S.frame_ne_zero _ z hz'), mul_one]
  rw [← h1 f, ← h1 g, h]

/-- **The normal operator on functions.** -/
theorem normalOperator_toSection_and
    (hf : f ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign)) :
    normalOperator α J u b (S.toSection f) = S.toForm (S.operator b f) ∧
      (S.toForm (S.operator b f) ∈ normalTargets α J u →
        S.operator b f ∈ surfaceSpace (sumCurve e u) (onSum e lab.sign)) := by
  refine ⟨S.normalOperator_toSection b f hf, fun h => ?_⟩
  obtain ⟨g, hg, h1⟩ := S.isIdentification.bijOn'.surjOn h
  have h2 : g = S.operator b f :=
    S.eq_of_toForm_eq hα hJ (fun p hp => (hg.1 p hp).trans (if_pos hp).symm) h1
  exact h2 ▸ hg

end SectionModel

private theorem bijOn_apply_unit {A W : Type*} {F : A → Unit → W} {S : Set A} {T : Set (Unit → W)}
    (h : BijOn F S T) : BijOn (fun a => F a ()) S {w | (fun _ => w) ∈ T} :=
  ⟨h.mapsTo, fun _ ha _ hb hab => h.injOn ha hb (funext fun _ => hab), fun _ hw =>
    (h.surjOn hw).imp fun _ ha => ⟨ha.1, congrFun ha.2 ()⟩⟩

/-- Functions on the curves identify the admitted spaces if they do so on each curve. -/
theorem isIdentification_onSum {e : Fin n ≃ ι} {σ : (k : ι) → (u k).Domain → ℤˣ}
    {E : (k : ι) → (u k).Domain → ℝ × Space} {X : (k : ι) → (u k).Domain → ℂ}
    {S : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] SectionAlong u}
    {G : ((sumCurve e u).Domain → ℂ) →ₗ[ℝ] FormAlong u}
    (hS : ∀ f i, S f (e i) = frameSection α J (u (e i)) (E (e i)) (fun z => f ⟨i, z⟩) ())
    (hG : ∀ f i, G f (e i) = frameForm α J (u (e i)) (E (e i)) (X (e i)) (fun z => f ⟨i, z⟩) ())
    (h : ∀ k, BijOn (frameSection α J (u k) (E k)) (surfaceFields (u k) (σ k))
        (normalSections α J fun _ : Unit => u k) ∧
      BijOn (frameForm α J (u k) (E k) (X k)) (surfaceFields (u k) (σ k))
        (normalTargets α J fun _ : Unit => u k) ∧
      ((fun q f => q (frameSection α J (u k) (E k) f)) '' normalForms fun _ : Unit => u k) =
        surfaceForms (u k)) :
    IsIdentification S G (surfaceSpace (sumCurve e u) (onSum e σ))
      (surfaceSpace (sumCurve e u) (onSum e σ)) (surfaceForms (sumCurve e u))
      (normalSections α J u) (normalTargets α J u) (normalForms u) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : normalSections α J u = {η | ∀ k, η k ∈
        {η | (fun _ : Unit => η) ∈ normalSections α J fun _ : Unit => u k}} :=
      Set.ext fun _ => ⟨fun h k _ => h k, fun h k => h k ()⟩
    rw [h1]
    exact bijOn_onSum (fun k => bijOn_apply_unit (h k).1) hS fun _ => onSum_mem_surfaceFields
  · have h1 : normalTargets α J u = {η | ∀ k, η k ∈
        {η | (fun _ : Unit => η) ∈ normalTargets α J fun _ : Unit => u k}} :=
      Set.ext fun _ => ⟨fun h k _ => h k, fun h k => h k ()⟩
    rw [h1]
    exact bijOn_onSum (fun k => bijOn_apply_unit (h k).2.1) hG fun _ => onSum_mem_surfaceFields
  · ext q
    constructor
    · rintro ⟨_, ⟨k, z, hz, w, rfl⟩, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective k
      exact ⟨⟨i, z⟩, toSum_mem_interior.2 hz, w.comp (complexLine α J _ (E (e i) z)),
        funext fun f => congrArg w (congrFun (hS f i) z)⟩
    · rintro ⟨⟨i, z⟩, hz, w, rfl⟩
      have h1 : (fun f => w (f z)) ∈ surfaceForms (u (e i)) := ⟨z, toSum_mem_interior.1 hz, w, rfl⟩
      rw [← (h _).2.2] at h1
      obtain ⟨_, ⟨_, z', hz', w', rfl⟩, h1⟩ := h1
      exact ⟨_, ⟨e i, z', hz', w', rfl⟩, funext fun f =>
        (congrArg w' (congrFun (hS f i) z')).trans (congrFun h1 fun z => f ⟨i, z⟩)⟩

/-- **Normal sections as functions on the union of the curves.** -/
theorem nonempty_sectionModel [CompactSpace M] [T2Space M] (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) (hu : ∀ k, (u k).IsCurve α J)
    (hi : ∀ k, ∀ z ∈ (u k).interior, Function.Injective (curveDeriv (u k) z))
    {d : OrientationData α J} {lab : EndLabels u} (h : lab.IsLabelling d) (e : Fin n ≃ ι) :
    Nonempty (SectionModel d lab e) := by
  have : Finite ι := .of_equiv _ e
  have hO (k) (p) (hp : p ∈ (u k).punctures) : lab.orbit k p ∈ reebOrbits α :=
    (h k p hp).1.mem_reebOrbits
  obtain ⟨ψ, hψ, hψα, hψC⟩ := d.exists_commonFrame hα
    (𝒪 := ⋃ k, ⋃ p ∈ (u k).punctures, {lab.orbit k p})
    (finite_iUnion fun k => (u k).punctures.finite_toSet.biUnion fun p _ => finite_singleton _)
    (iUnion_subset fun k => iUnion₂_subset fun p hp => singleton_subset_iff.2 (hO k p hp))
  replace hψC (k) (p) (hp : p ∈ (u k).punctures) :=
    hψC (lab.orbit k p) (mem_iUnion_of_mem k (mem_biUnion hp rfl))
  have hC (k) (p) (hp : p ∈ (u k).punctures) : (u k).IsEnd α p (lab.sign k p) (lab.orbit k p)
      (lab.cover k p) ∧ ∀ y ∈ lab.orbit k p, Manifold.extDeriv (𝓡 3) α y ![ψ y, J y (ψ y)] = 1 :=
    ⟨(h k p hp).1, fun y hy => by
      rw [(hψC k p hp).self_of_nhdsSet y hy]
      exact (d.isFrame _ (hO k p hp)).2.2 y hy⟩
  obtain ⟨φ, hφ, -⟩ := id hn
  have hx (k) (p) : ∃ x, p ∈ (u k).punctures → d.start (lab.orbit k p) = some x ∧
      0 < lab.cover k p * d.period (lab.orbit k p) ∧
        φ (lab.cover k p * d.period (lab.orbit k p)) x = x ∧ ∀ t, φ t x ∈ lab.orbit k p := by
    by_cases hp : p ∈ (u k).punctures
    · obtain ⟨γ, hγ, hγC, hγ0⟩ := d.isReebOrbit _ (hO k p hp)
      have h1 (t : ℝ) : φ t (γ 0) = γ t := by rw [flow_trajectory hα hφ hγ.2.1, add_zero]
      exact ⟨γ 0, fun _ => ⟨hγ0, mul_pos (Nat.cast_pos.2 (h k p hp).1.1) hγ.1,
        (h1 _).trans (hγ.2.2.1.nat_mul _).eq, fun t => hγC ▸ (h1 t).symm ▸ mem_range_self t⟩⟩
    · exact ⟨((u k).map p).2, fun h => (hp h).elim⟩
  choose x hx using hx
  have hX (k) := IsEndFrame.exists_isLineFrame hα hn hJ (hu k) (hi k)
    (⟨hψ, hψα, fun p hp => ⟨_, _, hC k p hp⟩⟩ : IsEndFrame α J (u k) (lab.sign k) ψ)
  choose t E l X hE hX using hX
  have hT (k) := exists_isSurfacePotential_normalOperator hα hn hJ (hu k) (hi k) (hC k) hψ hψα
    (hE k) (hX k) hφ (x := x k) (τ := fun p => lab.cover k p * d.period (lab.orbit k p))
    (θ := lab.turn k) fun p hp => ⟨(hx k p hp).2.1, (hx k p hp).2.2.1,
      (h k p hp).2 φ hφ _ (hx k p hp).1⟩
  choose T hT hTf using hT
  have hS (k) := bijOn_frameSection hα hn hJ (hu k) (hi k) (fun p hp => ⟨(hC k p hp).1, fun y hy =>
    ⟨hψα y, fun h0 => zero_ne_one ((ContinuousAlternatingMap.map_coord_zero _ 0 h0).symm.trans
      ((hC k p hp).2 y hy))⟩⟩) hψ hψα (hE k) (hX k)
  obtain ⟨S, hS1⟩ := exists_linearMap_onSum (e := e) (u := u) fun k =>
    ({ toFun := fun f => frameSection α J (u k) (E k) f ()
       map_add' := fun f g => congrFun (frameSection_add α J (u k) (E k) f g) ()
       map_smul' := fun c f => congrFun (frameSection_smul α J (u k) (E k) c f) () } :
      ((u k).Domain → ℂ) →ₗ[ℝ] (u k).Domain → ℝ × Space)
  obtain ⟨G, hG1⟩ := exists_linearMap_onSum (e := e) (u := u) fun k =>
    LinearMap.proj () ∘ₗ frameFormMap α J (u k) (E k) (X k)
  replace hS1 (f i) : S f (e i) =
    frameSection α J (u (e i)) (E (e i)) (fun z => f ⟨i, z⟩) () := hS1 f i
  replace hG1 (f i) : G f (e i) =
    frameForm α J (u (e i)) (E (e i)) (X (e i)) (fun z => f ⟨i, z⟩) () := hG1 f i
  refine ⟨{
    fieldTurns := onSum e l
    field := onSum e X
    turns := t
    frame := E
    potential := onSum e T
    limit := onSum e fun k p => turnedLoop (t k p) fun s => asymptoticPotential α J ψ φ (x k p)
      (lab.cover k p * d.period (lab.orbit k p)) (s + lab.turn k p)
    toSection := S
    toForm := G
    isSurfaceField := .sum hX
    isSurfacePotential := .sum hT
    frame_ne_zero := fun k z hz => (hE k).ne_zero z hz
    frame_eq := fun k p hp => ?_
    limit_eq := fun i p hp φ' hφ' x' hx' => ?_
    toSection_apply := fun f i z => congrFun (hS1 f i) z
    toForm_apply := fun f i z hz => ?_
    isIdentification := isIdentification_onSum hS1 hG1 hS
    normalOperator_toSection := fun b f hf => ?_ }⟩
  · filter_upwards [(hE k).eventually_eq p hp,
      ((hC k p hp).1.tendsToEnd hα).near (hψC k p hp)] with z h1 h2
    rw [h1, h2 0 ⟨le_rfl, zero_le_one⟩]
  · obtain rfl : φ' = φ := funext₂ fun s y => by
      simpa only [hφ'.2.1, add_zero] using (flow_trajectory hα hφ (hφ'.2.2 y) s 0).symm
    obtain rfl : x (e i) p = x' := Option.some.inj ((hx _ p hp).1.symm.trans hx')
    have h1 (s : ℝ) := (hψC _ p hp).self_of_nhdsSet _ ((hx _ p hp).2.2.2 s)
    have h2 := h1 0
    rw [hφ.2.1] at h2
    have h3 : framedFlow α J ψ φ' (x (e i) p) =
        framedFlow α J (d.frame (lab.orbit (e i) p)) φ' (x (e i) p) :=
      funext fun s => by simp only [framedFlow, h1, h2]
    simp only [onSum, asymptoticPotential, h3]
  · rw [hG1]
    exact frameForm_apply ((hX _).ne_zero z hz) _
  · obtain ⟨g, rfl⟩ := surjective_onSum f
    funext k
    obtain ⟨i, rfl⟩ := e.surjective k
    refine (congrArg (fun η => normalOperator α J (fun _ : Unit => u (e i)) (fun _ => b (e i))
      (fun _ => η) ()) (hS1 _ i)).trans ((congrFun (hTf (e i) (b (e i)) (g (e i))
        (onSum_mem_surfaceFields.1 hf _).2.1) ()).trans ?_)
    exact ((congrArg (fun q => G q (e i)) (surfaceOperator_onSum (e := e) (T := fun k z => T k z -
      (b k z / 2) • (T k z + mulI.comp ((T k z).comp mulI))))).trans (hG1 _ i)).symm

end FarFloer.Taubes
