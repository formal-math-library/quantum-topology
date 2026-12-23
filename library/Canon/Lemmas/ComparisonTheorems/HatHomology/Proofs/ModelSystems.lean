/-
Lemmas only: partners of the coherent systems of a diagram and of its model stabilisation.
-/
import Canon.Lemmas.ComparisonTheorems.HatHomology.DiscClass
import Canon.Lemmas.ComparisonTheorems.HatHomology.Proofs.ModelCounts
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.SplitSystems

/-!
# Systems of the model stabilisation

The classes of a diagram and of its model correspond through their domains, up to constants.  Two
coherent systems differ by a sign of the classes that multiplies and sees only the domain up to
constants, so such signs pass from the diagram to the model and back.  Hence one pair of systems
that gives the discs of the diagram and the discs with the crossing added one sign gives a partner
to every system on either side.

## Main definitions

* `ComparisonTheorems.HatHomology.IsContinued φ ψ`: the class `ψ` of the model has the domain of `φ`.
* `ComparisonTheorems.HatHomology.RatiosAgree`: systems with equal ratios.

## Main results

* `ComparisonTheorems.HatHomology.exists_system_of_model`,
  `ComparisonTheorems.HatHomology.exists_system_on_model`: the partners.
* `ComparisonTheorems.HatHomology.isContinued_of_glueDisk`: discs with the crossing added.

This file contains lemmas and auxiliary predicates.
-/

open Set Metric Topology Function HeegaardFloer SymmetricProductSpace FloerAnalysis FloerAnalysis.BP
open FloerAnalysis.Stab FloerAnalysis.Orientation PointedDiagram FarFloer.Signs
open FarFloer.Based (IsClassSign)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace ComparisonTheorems.HatHomology

variable {D : PointedDiagram} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)}

/-- The function is a domain of the class. -/
abbrev HasDomain {D : PointedDiagram} {x y : D.Generator} (φ : DiscClass D x y)
    (f : D.Surface → ℤ) : Prop :=
  IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f

/-- A domain of a class is constant on the regions. -/
theorem HasDomain.eq_on_regions {D : PointedDiagram} {x y : D.Generator} {φ : DiscClass D x y}
    {f : D.Surface → ℤ} (hf : HasDomain φ f) :
    ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      ∀ q ∈ connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) p, f q = f p :=
  fun _ hp _ hq => hf.eq_of_mem_connectedComponentIn (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) hp hq

section Classes

variable {x y x₂ y₂ : D.Generator} {x' y' x₂' y₂' : (modelDiagram D c hc hdis).Generator}
  {φ : DiscClass D x y} {φ₂ : DiscClass D x₂ y₂} {ψ : DiscClass (modelDiagram D c hc hdis) x' y'}
  {ψ₂ : DiscClass (modelDiagram D c hc hdis) x₂' y₂'} {f f₂ : D.Surface → ℤ}
  {g g₂ : (modelDiagram D c hc hdis).Surface → ℤ} {k : ℤ}

/-- The class `ψ` of the model *continues* the class `φ`: on the old piece its domain is that of `φ`
up to a constant. -/
def IsContinued (φ : DiscClass D x y) (ψ : DiscClass (modelDiagram D c hc hdis) x' y') : Prop :=
  ∃ (f : D.Surface → ℤ) (g : (modelDiagram D c hc hdis).Surface → ℤ) (n : ℤ),
    HasDomain φ f ∧ HasDomain ψ g ∧ ∀ p ∈ (oldPiece c).source,
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) → g (oldPiece c p) = f p + n

/-- The relation holds for all domains of the two classes. -/
theorem IsContinued.exists_eq (h : IsContinued φ ψ) (hf : HasDomain φ f) (hg : HasDomain ψ g) :
    ∃ n, ∀ p ∈ (oldPiece c).source, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
      g (oldPiece c p) = f p + n := by
  obtain ⟨f₁, g₁, n, hf₁, hg₁, h⟩ := h
  refine ⟨n, fun p hp hpo => ?_⟩
  rw [hg.eqOn hg₁ ((oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hp).2 hpo), h p hp hpo,
    hf.eqOn hf₁ hpo]

/-- The model sees constants added to the domain of the diagram. -/
theorem IsContinued.eq_add_model (h : IsContinued φ ψ) (h₂ : IsContinued φ₂ ψ₂)
    (hf : HasDomain φ f) (hf₂ : HasDomain φ₂ f₂) (hg : HasDomain ψ g) (hg₂ : HasDomain ψ₂ g₂)
    (hk : ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f₂ p = f p + k) :
    ∃ n, ∀ q ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper), g₂ q = g q + n := by
  obtain ⟨n, hn⟩ := h.exists_eq hf hg
  obtain ⟨n₂, hn₂⟩ := h₂.exists_eq hf₂ hg₂
  have key : ∀ p ∈ (oldPiece c).source, oldPiece c p ∈ modelOff D c →
      g₂ (oldPiece c p) = g (oldPiece c p) + (k + n₂ - n) := fun p hp hpo => by
    have hp' := (oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hp).1 hpo
    rw [hn₂ p hp hp', hn p hp hp', hk p hp']
    ring
  refine ⟨k + n₂ - n, fun q (hq : q ∈ modelOff D c) => ?_⟩
  by_cases ht : q ∈ (oldPiece c).target
  · have := key _ ((oldPiece c).map_target ht) (by rwa [(oldPiece c).right_inv ht])
    rwa [(oldPiece c).right_inv ht] at this
  · obtain ⟨hm, hmc⟩ := neckPoint_mem (hc := hc)
    have hneck := oldMap_mem_neckSet (oldPiece_source_subset c hm) hmc
    have hqn := mem_neckSet_of_notMem (hc := hc) hq ht
    rw [eq_of_mem_neckSet (hc := hc) (hdis := hdis) hg₂.eq_on_regions hqn hneck,
      eq_of_mem_neckSet (hc := hc) (hdis := hdis) hg.eq_on_regions hqn hneck]
    exact key _ hm (neckSet_subset_offCurves (hc := hc) (hdis := hdis) hneck)

/-- The diagram sees constants added to the domain of the model. -/
theorem IsContinued.eq_add_diagram (h : IsContinued φ ψ) (h₂ : IsContinued φ₂ ψ₂)
    (hf : HasDomain φ f) (hf₂ : HasDomain φ₂ f₂) (hg : HasDomain ψ g) (hg₂ : HasDomain ψ₂ g₂)
    (hk : ∀ q ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
      (range ∘ (modelDiagram D c hc hdis).upper), g₂ q = g q + k) :
    ∃ n, ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f₂ p = f p + n := by
  obtain ⟨n, hn⟩ := h.exists_eq hf hg
  obtain ⟨n₂, hn₂⟩ := h₂.exists_eq hf₂ hg₂
  have key : ∀ p ∈ (oldPiece c).source, p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) →
      f₂ p = f p + (k + n - n₂) := fun p hp hpo => by
    have := hk _ ((oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hp).2 hpo)
    rw [hn₂ p hp hpo, hn p hp hpo] at this
    linarith
  refine ⟨k + n - n₂, fun p hp => ?_⟩
  by_cases hpc : p ∈ (c.coord 0).source
  · obtain ⟨hm, hmc⟩ := neckPoint_mem (hc := hc)
    have hpt : ∀ {f : D.Surface → ℤ} {x y : D.Generator} {φ : DiscClass D x y}, HasDomain φ f →
        f p = f ((c.coord 0).symm 1) := fun hf =>
      (eq_point_of_mem_coord (hc := hc) (hdis := hdis) hf.eq_on_regions hpc).trans
        (eq_point_of_mem_coord (hc := hc) (hdis := hdis) hf.eq_on_regions hmc).symm
    rw [hpt hf₂, hpt hf]
    exact key _ hm fun h => (circles_subset (hc := hc) (hdis := hdis) h).2 hmc
  · exact key p (mem_oldPiece_source c hc hpc) hp

/-- Juxtapositions continue juxtapositions. -/
theorem IsContinued.juxtapose {z : D.Generator} {z' : (modelDiagram D c hc hdis).Generator}
    {η : DiscClass D y z} {η' : DiscClass (modelDiagram D c hc hdis) y' z'}
    (h : IsContinued φ ψ) (h' : IsContinued η η') :
    IsContinued (x := x) (y := z) (x' := x') (y' := z') (FloerAnalysis.juxtapose φ η)
      (FloerAnalysis.juxtapose ψ η') := by
  obtain ⟨f, g, n, hf, hg, h⟩ := h
  obtain ⟨f', g', n', hf', hg', h'⟩ := h'
  exact ⟨f + f', g + g', n + n', isDomain_juxtapose x.2 y.2 z.2 hf hf',
    isDomain_juxtapose x'.2 y'.2 z'.2 hg hg', fun p hp hpo => by
      show g _ + g' _ = f p + f' p + _
      rw [h p hp hpo, h' p hp hpo]
      ring⟩

variable (hc hdis) in
/-- Every class is continued. -/
theorem exists_isContinued_model (φ : DiscClass D x y) :
    ∃ ψ : DiscClass (modelDiagram D c hc hdis) (modelGenerator hc hdis x)
      (modelGenerator hc hdis y), IsContinued φ ψ := by
  obtain ⟨f, hf⟩ := exists_isDomain φ
  obtain ⟨ψ, g, hg, hold, -⟩ := exists_class_model (hc := hc) (hdis := hdis) hf
  exact ⟨ψ, f, g, 0, hf, hg, fun p hp hpo => by
    rw [coe_oldPiece, hold p (oldPiece_source_subset c hp) hpo, add_zero]⟩

/-- Every class of the model continues one. -/
theorem exists_isContinued_diagram (ψ : DiscClass (modelDiagram D c hc hdis) x' y') :
    ∃ φ : DiscClass D ((modelGenerator hc hdis).symm x') ((modelGenerator hc hdis).symm y'),
      IsContinued φ ψ := by
  obtain ⟨x, rfl⟩ := (modelGenerator hc hdis).surjective x'
  obtain ⟨y, rfl⟩ := (modelGenerator hc hdis).surjective y'
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  obtain ⟨φ, f, n, hf, hold, -⟩ := exists_class_of_model (x := x) (y := y) hg
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact ⟨φ, f, g, n, hf, hg, fun p hp hpo => by
    rw [coe_oldPiece, hold p (oldPiece_source_subset c hp) hpo]⟩

/-- **A disc with the crossing added** continues the class of the disc. -/
theorem isContinued_of_glueDisk
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin (D.d + 1) → ℂ)
      (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    {ψ : DiscClass (modelDiagram D c hc hdis) (modelGenerator hc hdis x) (modelGenerator hc hdis y)}
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y φ)
    (hs : ∀ u ∈ O, ∀ v, ∀ a ∈ points (u v), a ∈ (oldPiece c).source)
    (hO' : glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) '' O ∈
      unparametrizedModuli 𝓘(ℝ, Fin (D.d + 1) → ℂ) J'
        (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 ψ) : IsContinued φ ψ := by
  obtain ⟨u, hu, rfl⟩ := id hO
  obtain ⟨-, huW, rfl, -⟩ := id hu
  have huO : u ∈ {v | IsTranslate u v} := IsTranslate.refl u
  obtain ⟨v, hv, hvO⟩ := id hO'
  obtain ⟨r, hr⟩ := GLUB.exists_translate_eq (hvO.le (mem_image_of_mem _ huO))
  obtain ⟨-, hgW, hgφ, -⟩ : glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) u ∈
      moduliSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) J' (torus (range ∘ (modelDiagram D c hc hdis).lower))
        (torus (range ∘ (modelDiagram D c hc hdis).upper)) (modelGenerator hc hdis x).1
        (modelGenerator hc hdis y).1 ψ := hr ▸ translate_mem_moduliSpace hv r
  subst hgφ
  obtain ⟨f, hf⟩ := exists_isDomain (Quot.mk _ ⟨u, huW⟩ : DiscClass D x y)
  obtain ⟨g, hg⟩ := exists_isDomain (Quot.mk _ ⟨_, hgW⟩ : DiscClass (modelDiagram D c hc hdis)
    (modelGenerator hc hdis x) (modelGenerator hc hdis y))
  refine ⟨f, g, 0, hf, hg, fun p hp hpo => ?_⟩
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves hpo
  obtain ⟨hqa, hqb⟩ := notMem_of_mem_offCurves
    ((oldPiece_mem_offCurves_iff (hc := hc) (hdis := hdis) hp).2 hpo)
  have hbd : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → p ∉ points (u z) := fun z hz hm => by
    rcases le_total 0 (z : ℂ).re with hre | hre
    exacts [FloerAnalysis.notMem_points_of_mem_torus hpa (huW.2.2.1 z hz hre) hm,
      FloerAnalysis.notMem_points_of_mem_torus hpb (huW.2.2.2 z hz hre) hm]
  rw [add_zero]
  have hold : HasWindingAt (oldPiece c p) (glueDisk (oldPiece c) (newMap c (AngleTorus.mk 1 1)) u)
    (g (oldPiece c p)) := @hasWindingAt_of_isDomain _ _ _ (riemannSurface_modelSurface c) _ _ _ _
      _ _ _ hgW _ hg _ hqa hqb
  exact hold.unique (FarFloer.Based.hasWindingAt_glueDisk (contMDiffOn_oldPiece c).1
    (contMDiffOn_oldPiece c).2 (disjoint_oldPiece_torusBand c)
    (newMap_mem_torusBand c hc (mk_notMem_torusCoord_source 1).1) (hs u huO) hp hbd
    (hasWindingAt_of_isDomain huW hf hpa hpb))

end Classes

section Systems

variable {A : AnalyticData D} {A' : AnalyticData (modelDiagram D c hc hdis)}

/-- The ratio of two systems of the diagram and that of two systems of the model *agree*: on classes
that continue each other they are equal. -/
def RatiosAgree (o₀ o : FarFloer.Based.Systems (toBasedData A))
    (o₀' o' : FarFloer.Based.Systems (toBasedData A')) : Prop :=
  ∀ (x y : D.Generator) (φ : DiscClass D x y) (ψ : DiscClass (modelDiagram D c hc hdis)
    (modelGenerator hc hdis x) (modelGenerator hc hdis y)), IsContinued φ ψ →
      ∃ ε : ℤˣ, HasSignRatio (x := x) (y := y) o₀ o φ ε ∧ HasSignRatio
        (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y) o₀' o' ψ ε

/-- **Every system of the model has a partner on the diagram**, for a fixed pair of systems. -/
theorem exists_system_of_model (o₀ : FarFloer.Based.Systems (toBasedData A))
    (o₀' o' : FarFloer.Based.Systems (toBasedData A')) : ∃ o, RatiosAgree o₀ o o₀' o' := by
  obtain ⟨χ, hχ, hr⟩ := FarFloer.Based.exists_classSign o₀' o'
  choose Ψ hΨ using fun (x y : D.Generator) (φ : DiscClass D x y) =>
    exists_isContinued_model hc hdis φ
  have key : ∀ {x y : D.Generator} {φ φ₂ : DiscClass D x y}
      {ψ ψ₂ : DiscClass (modelDiagram D c hc hdis) (modelGenerator hc hdis x)
        (modelGenerator hc hdis y)} {f f₂ : D.Surface → ℤ} {k : ℤ}, IsContinued φ ψ →
      IsContinued φ₂ ψ₂ → HasDomain φ f → HasDomain φ₂ f₂ →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), f₂ p = f p + k) →
      χ (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y) ψ₂ =
        χ (x := modelGenerator hc hdis x) (y := modelGenerator hc hdis y) ψ :=
    fun {x y φ φ₂ ψ ψ₂ f f₂ k} h h₂ hf hf₂ hk => by
      obtain ⟨g, hg⟩ := exists_isDomain ψ
      obtain ⟨g₂, hg₂⟩ := exists_isDomain ψ₂
      obtain ⟨n, hn⟩ := h.eq_add_model h₂ hf hf₂ hg hg₂ hk
      exact hχ.eq_of_add_const n hg hg₂ hn
  obtain ⟨o, ho⟩ := exists_orientation_of_character D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses o₀ (κ := fun x y φ => χ (x := modelGenerator hc hdis x)
      (y := modelGenerator hc hdis y) (Ψ x y φ))
    (fun x y z φ φ' => by
      obtain ⟨f, hf⟩ := exists_isDomain (FloerAnalysis.juxtapose φ φ' : DiscClass D x z)
      rw [← hχ.mul]
      exact key ((hΨ x y φ).juxtapose (hΨ y z φ')) (hΨ x z _) hf hf fun _ _ => (add_zero _).symm)
    fun x y φ φ' F F' k hF hF' hk => key (hΨ x y φ) (hΨ x y φ') hF hF' hk
  refine ⟨o, fun x y φ ψ h => ⟨_, ho φ, ?_⟩⟩
  obtain ⟨f, hf⟩ := exists_isDomain φ
  rw [key h (hΨ x y φ) hf hf fun _ _ => (add_zero _).symm]
  exact hr _ _ ψ

/-- **Every system of the diagram has a partner on the model**, for a fixed pair of systems. -/
theorem exists_system_on_model (o₀ o : FarFloer.Based.Systems (toBasedData A))
    (o₀' : FarFloer.Based.Systems (toBasedData A')) : ∃ o', RatiosAgree o₀ o o₀' o' := by
  obtain ⟨χ, hχ, hr⟩ := FarFloer.Based.exists_classSign o₀ o
  choose Φ hΦ using fun (x' y' : (modelDiagram D c hc hdis).Generator)
    (ψ : DiscClass (modelDiagram D c hc hdis) x' y') => exists_isContinued_diagram ψ
  have key : ∀ {x y : D.Generator} {x' y' : (modelDiagram D c hc hdis).Generator}
      {φ φ₂ : DiscClass D x y} {ψ ψ₂ : DiscClass (modelDiagram D c hc hdis) x' y'}
      {g g₂ : (modelDiagram D c hc hdis).Surface → ℤ} {k : ℤ}, IsContinued φ ψ →
      IsContinued φ₂ ψ₂ → HasDomain ψ g → HasDomain ψ₂ g₂ →
      (∀ q ∈ offCurves (range ∘ (modelDiagram D c hc hdis).lower)
        (range ∘ (modelDiagram D c hc hdis).upper), g₂ q = g q + k) →
      χ (x := x) (y := y) φ₂ = χ (x := x) (y := y) φ :=
    fun {x y x' y' φ φ₂ ψ ψ₂ g g₂ k} h h₂ hg hg₂ hk => by
      obtain ⟨f, hf⟩ := exists_isDomain φ
      obtain ⟨f₂, hf₂⟩ := exists_isDomain φ₂
      obtain ⟨n, hn⟩ := h.eq_add_diagram h₂ hf hf₂ hg hg₂ hk
      exact hχ.eq_of_add_const n hf hf₂ hn
  obtain ⟨o', ho'⟩ := exists_orientation_of_character
    (modelDiagram D c hc hdis).isCurveFamily_lower (modelDiagram D c hc hdis).isCurveFamily_upper
    (modelDiagram D c hc hdis).crosses o₀' (κ := fun x' y' ψ =>
      χ (x := (modelGenerator hc hdis).symm x') (y := (modelGenerator hc hdis).symm y') (Φ x' y' ψ))
    (fun x y z ψ ψ' => by
      obtain ⟨g, hg⟩ := exists_isDomain
        (FloerAnalysis.juxtapose ψ ψ' : DiscClass (modelDiagram D c hc hdis) x z)
      rw [← hχ.mul]
      exact key ((hΦ x y ψ).juxtapose (hΦ y z ψ')) (hΦ x z _) hg hg fun _ _ => (add_zero _).symm)
    fun x y ψ ψ' F F' k hF hF' hk => key (hΦ x y ψ) (hΦ x y ψ') hF hF' hk
  refine ⟨o', fun x y φ ψ h => ⟨χ (x := x) (y := y) φ, hr x y φ, ?_⟩⟩
  obtain ⟨g, hg⟩ := exists_isDomain ψ
  have hχφ : ∀ (x₁ y₁ : D.Generator) (φ₁ : DiscClass D x₁ y₁), x₁ = x → y₁ = y →
      IsContinued φ₁ ψ → χ (x := x₁) (y := y₁) φ₁ = χ (x := x) (y := y) φ := by
    rintro _ _ φ₁ rfl rfl h₁
    exact key h h₁ hg hg fun _ _ => (add_zero _).symm
  rw [← hχφ _ _ _ ((modelGenerator hc hdis).symm_apply_apply x)
    ((modelGenerator hc hdis).symm_apply_apply y) (hΦ _ _ ψ)]
  exact ho' ψ

end Systems

end ComparisonTheorems.HatHomology

end
