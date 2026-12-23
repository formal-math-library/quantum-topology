import Canon.AlgebraicTopology.Spectrum.Thom.Units
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Int

universe u v w w'

open CategoryTheory Limits HomotopicalAlgebra

namespace EInfinityRingSpace

variable {P : Operad.EInfinityPair.{u}} {R : Type u} [CommRing R]

theorem pi0Mul_ofCommRing_mk (a b : R) :
    (ofCommRing P R).pi0Mul (.mk a) (.mk b) = .mk (a * b) := by
  show ZerothHomotopy.mk (X := (ofCommRing P R).carrier) (∏ i : Fin 2, ![a, b] i : R) = _
  rw [Fin.prod_univ_two]
  rfl

theorem pi0One_ofCommRing : (ofCommRing P R).pi0One = .mk (1 : R) := by
  show ZerothHomotopy.mk (X := (ofCommRing P R).carrier) (∏ i : Fin 0, (Fin.elim0 i : R) : R) = _
  rw [Fin.prod_univ_zero]

theorem eq_of_mk_eq_ofCommRing {a b : R}
    (h : (ZerothHomotopy.mk a : ZerothHomotopy (ofCommRing P R).carrier) = .mk b) : a = b := by
  have : DiscreteTopology (ofCommRing P R).carrier := ⟨rfl⟩
  obtain ⟨γ⟩ := Quotient.exact h
  exact γ.source.symm.trans ((PreconnectedSpace.constant inferInstance γ.continuous).trans γ.target)

/-- `GL₁(HR)` for a discrete commutative ring `R` is the group of units `R^×`. -/
theorem spaceOfUnits_ofCommRing : (ofCommRing P R).spaceOfUnits = {x : R | IsUnit x} := by
  ext x
  constructor
  · rintro ⟨y, h, -⟩
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective y
    rw [pi0Mul_ofCommRing_mk (P := P) (R := R) x y, pi0One_ofCommRing] at h
    exact .of_mul_eq_one _ (eq_of_mk_eq_ofCommRing h)
  · rintro ⟨u, rfl⟩
    refine ⟨.mk (↑u⁻¹ : R), ?_, ?_⟩ <;>
      rw [pi0Mul_ofCommRing_mk, pi0One_ofCommRing] <;> simp

/-- `GL₁(Hℤ) ≃ {±1}`. -/
theorem spaceOfUnits_ofCommRing_int (P : Operad.EInfinityPair.{0}) :
    (ofCommRing P ℤ).spaceOfUnits = ({1, -1} : Set ℤ) := by
  rw [spaceOfUnits_ofCommRing]
  ext x
  simp [Int.isUnit_iff]

/-- For `ℝ` with its Euclidean topology, `π₀ = ∗`, so every point (`0` included) is a unit of
`π₀`: `GL₁` is a union of components, not the strict units. -/
theorem spaceOfUnits_ofTopologicalRing_real (P : Operad.EInfinityPair.{0}) :
    (ofTopologicalRing P ℝ).spaceOfUnits = Set.univ := by
  have : Subsingleton (ZerothHomotopy (ofTopologicalRing P ℝ).carrier) :=
    inferInstanceAs (Subsingleton (ZerothHomotopy ℝ))
  exact Set.eq_univ_of_forall fun x =>
    ⟨.mk x, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

end EInfinityRingSpace

namespace Submonoid

/-- On a discrete monoid, homotopy automorphisms are the units. -/
theorem homotopyAutomorphisms_eq_isUnit_submonoid (E : Type*) [Monoid E] [TopologicalSpace E]
    [DiscreteTopology E] [ContinuousMul E] :
    homotopyAutomorphisms E = IsUnit.submonoid E := by
  have hj : ∀ a b : E, Joined a b ↔ a = b := by
    intro a b
    refine ⟨fun h => ?_, fun h => h ▸ Joined.refl a⟩
    obtain ⟨γ⟩ := h
    exact γ.source.symm.trans ((PreconnectedSpace.constant inferInstance γ.continuous).trans
      γ.target)
  ext f
  show (∃ g, Joined (f * g) 1 ∧ Joined (g * f) 1) ↔ IsUnit f
  simp only [hj]
  exact isUnit_iff_exists.symm

/-- `0` is not a homotopy automorphism of the discrete monoid `(ℤ, ·)`. -/
theorem zero_not_mem_homotopyAutomorphisms_int : (0 : ℤ) ∉ homotopyAutomorphisms ℤ := by
  rw [homotopyAutomorphisms_eq_isUnit_submonoid]
  exact not_isUnit_zero

/-- `(ℝ, ·)` is path connected, so every element, `0` included, is a homotopy automorphism. -/
theorem homotopyAutomorphisms_real : homotopyAutomorphisms ℝ = ⊤ :=
  eq_top_iff.2 fun _ _ => ⟨1, PathConnectedSpace.joined _ _, PathConnectedSpace.joined _ _⟩

end Submonoid

namespace HomotopicalAlgebra

variable {𝒞 : Type w} [Category.{w'} 𝒞] [ModelCategory 𝒞]

/-- The strict pushout of cofibrations `f`, `g` out of a cofibrant `X` is a homotopy pushout (the
span is its own cofibrant replacement). -/
theorem IsHomotopyPushout.of_hasPushout {X Y Z : 𝒞} {f : X ⟶ Y} {g : X ⟶ Z}
    (hX : cofibrations 𝒞 (initial.to X)) (hf : cofibrations 𝒞 f) (hg : cofibrations 𝒞 g) :
    IsHomotopyPushout (pushout.condition (f := f) (g := g)) := by
  refine ⟨X, Y, Z, f, g, 𝟙 X, 𝟙 Y, 𝟙 Z, by simp, by simp, hX, hf, hg,
    (weakEquivalences 𝒞).id_mem _, (weakEquivalences 𝒞).id_mem _,
    (weakEquivalences 𝒞).id_mem _, ?_⟩
  have : pushout.desc (𝟙 Y ≫ pushout.inl f g) (𝟙 Z ≫ pushout.inr f g)
      (by simp [pushout.condition]) = 𝟙 _ := by
    apply pushout.hom_ext <;> simp
  rw [this]
  exact (weakEquivalences 𝒞).id_mem _

/-- In a homotopy pushout square `f ≫ i = g ≫ j`, if `f` is a weak equivalence then so is `j`. -/
theorem IsHomotopyPushout.weakEquivalence_right_of_left {X Y Z W : 𝒞} {f : X ⟶ Y} {g : X ⟶ Z}
    {i : Y ⟶ W} {j : Z ⟶ W} {w : f ≫ i = g ≫ j} (h : IsHomotopyPushout w)
    (hf : weakEquivalences 𝒞 f) : weakEquivalences 𝒞 j := by
  obtain ⟨X', Y', Z', f', g', x, y, z, hfy, hgz, -, hcf, -, hx, hy, hz, hw⟩ := h
  have hf' : weakEquivalences 𝒞 f' := by
    refine (weakEquivalences 𝒞).of_postcomp f' y hy ?_
    rw [hfy]
    exact (weakEquivalences 𝒞).comp_mem _ _ hx hf
  have hinr : weakEquivalences 𝒞 (pushout.inr f' g') :=
    ((trivialCofibrations 𝒞).of_isPushout (IsPushout.of_hasPushout f' g').flip ⟨hcf, hf'⟩).2
  have hc : weakEquivalences 𝒞 (z ≫ j) := by
    have := (weakEquivalences 𝒞).comp_mem _ _ hinr hw
    rwa [pushout.inr_desc] at this
  exact (weakEquivalences 𝒞).of_precomp z _ hz hc

end HomotopicalAlgebra

namespace CoordinateFree

open OnePoint

theorem Sphere.intervalQuotient_zero : Sphere.intervalQuotient 0 = ∞ := by
  simp [Sphere.intervalQuotient]

theorem Sphere.intervalQuotient_one : Sphere.intervalQuotient 1 = ∞ := by
  simp [Sphere.intervalQuotient]

/-- `e : I → S¹` is onto. -/
theorem Sphere.surjective_intervalQuotient : Function.Surjective Sphere.intervalQuotient := by
  have key : ∀ h : Sphere 1 ≃ₜ Circle, Function.Surjective
      fun t : unitInterval => h.symm (Circle.exp (2 * Real.pi * t) * h ∞) := by
    intro h y
    have hπ := Real.pi_pos
    refine ⟨⟨Circle.angleDiff 1 (h y * (h ∞)⁻¹) / (2 * Real.pi),
      div_nonneg (Circle.angleDiff_nonneg _ _) (by positivity),
      (div_le_one (by positivity)).2 (Circle.angleDiff_lt_two_pi _ _).le⟩, ?_⟩
    have h2 : 2 * Real.pi * (Circle.angleDiff 1 (h y * (h ∞)⁻¹) / (2 * Real.pi)) =
        Circle.angleDiff 1 (h y * (h ∞)⁻¹) := by field_simp
    have h3 := Circle.exp_angleDiff_mul (x := 1) (y := h y * (h ∞)⁻¹)
    simp only [mul_one] at h3
    simp only [h2, h3, inv_mul_cancel_right, Homeomorph.symm_apply_apply]
  exact key _

/-- `e s = e t` only if `s = t` or both are endpoints of `I`. -/
theorem Sphere.intervalQuotient_eq_iff {s t : unitInterval}
    (hst : Sphere.intervalQuotient s = Sphere.intervalQuotient t) :
    s = t ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := by
  have key : ∀ h : Sphere 1 ≃ₜ Circle,
      h.symm (Circle.exp (2 * Real.pi * s) * h ∞) = h.symm (Circle.exp (2 * Real.pi * t) * h ∞) →
      s = t ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := by
    intro h hst
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (mul_right_cancel (h.symm.injective hst))
    have hπ := Real.pi_pos
    have hm' : (s : ℝ) = t + m := by
      have := congrArg (· / (2 * Real.pi)) hm
      field_simp at this
      linarith
    obtain ⟨hs0, hs1⟩ := s.2
    obtain ⟨ht0, ht1⟩ := t.2
    have hlt : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by linarith)
    have hgt : -2 < m := by exact_mod_cast (show (-2 : ℝ) < m by linarith)
    interval_cases m
    · exact Or.inr ⟨Or.inl (Subtype.ext (by rw [Set.Icc.coe_zero]; push_cast at hm'; linarith)),
        Or.inr (Subtype.ext (by rw [Set.Icc.coe_one]; push_cast at hm'; linarith))⟩
    · exact Or.inl (Subtype.ext (by simpa using hm'))
    · exact Or.inr ⟨Or.inr (Subtype.ext (by rw [Set.Icc.coe_one]; push_cast at hm'; linarith)),
        Or.inl (Subtype.ext (by rw [Set.Icc.coe_zero]; push_cast at hm'; linarith))⟩
  exact key _ hst

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {A : IndexingSet U}

/-- `Ω Y → p → b` is the constant map: the loops land over the basepoint of `b`. -/
theorem Prespectrum.loopsToFiber_comp_fiberι {X Y b : Prespectrum.{u, v} A} (f : b ⟶ Y) :
    Prespectrum.loopsToFiber (X := X) f ≫ Prespectrum.fiberι f = Prespectrum.constHom _ _ := by
  apply Prespectrum.Hom.ext
  funext V
  ext q
  rfl

/-- Exactness of `Ω Y → p → b` at `p`: a point of `p` comes from `Ω Y` iff it lies over `∗`. -/
theorem Prespectrum.exists_loopsToFiber_iff {X Y b : Prespectrum.{u, v} A} (f : b ⟶ Y) (V : A)
    (q : (Prespectrum.fiber f).space V) :
    (∃ r, (Prespectrum.loopsToFiber (X := X) f).map V r = q) ↔ q.1.1 = b.base V := by
  constructor
  · rintro ⟨r, rfl⟩
    rfl
  · intro h
    exact ⟨⟨(X.base V, q.1.2), q.2.1.trans (by rw [h]; exact f.map_base V), q.2.2⟩,
      Subtype.ext (Prod.ext h.symm rfl)⟩

/-- The adjoint `E → ΩΣE = F(S¹, E ∧ S¹)`, `x ↦ η(x, −)`, of the unit of a suspension `ΣE`. -/
def Spectrum.SuspensionObject.toLoop {E : Spectrum.{u, v} A} (S : E.SuspensionObject) :
    E.obj ⟶ Prespectrum.loop S.spectrum.obj where
  map V := ⟨fun x => ⟨(S.unit.map V).curry x, S.unit.map_base_right V x⟩,
    (S.unit.map V).curry.continuous.subtype_mk _⟩
  map_base V := Subtype.ext (ContinuousMap.ext fun _ => S.unit.map_base_left V _)
  map_structureMap V W h p :=
    Subtype.ext (ContinuousMap.ext fun _ => S.unit.map_structureMap V W h p _)

/-- `ΩY → Ff`, `δ ↦ (∗, δ ∘ e)` for `f : X → Y`: a based loop `S¹ → Y_V` read through
`e : I → S¹` as a path from `∗ = f(∗)` to `∗`. -/
noncomputable def Prespectrum.loopToFiber {X Y : Prespectrum.{u, v} A} (f : X ⟶ Y) :
    Prespectrum.loop Y ⟶ Prespectrum.fiber f where
  map V := ⟨fun δ => ⟨(X.base V, δ.1.comp Sphere.intervalQuotient),
      by
        show δ.1 (Sphere.intervalQuotient 0) = _
        rw [Sphere.intervalQuotient_zero, δ.2, f.map_base],
      by
        show δ.1 (Sphere.intervalQuotient 1) = _
        rw [Sphere.intervalQuotient_one, δ.2]⟩,
    (continuous_const.prodMk ((ContinuousMap.continuous_precomp _).comp
      continuous_subtype_val)).subtype_mk _⟩
  map_base _ := rfl
  map_structureMap V W h p := Subtype.ext (Prod.ext (X.structureMap_base V W h p.2).symm rfl)

/-- For `X` with one point at each level, `ΩY → Ff` is a bijection at every level:
`Ff ≅ ΩY`. -/
theorem Prespectrum.bijective_loopToFiber {X Y : Prespectrum.{u, v} A}
    [∀ V, Subsingleton (X.space V)] (f : X ⟶ Y) (V : A) :
    Function.Bijective ((Prespectrum.loopToFiber f).map V) := by
  constructor
  · intro δ δ' hδ
    have h := congrArg (fun q => q.1.2) hδ
    refine Subtype.ext (ContinuousMap.ext fun y => ?_)
    obtain ⟨t, rfl⟩ := Sphere.surjective_intervalQuotient y
    exact congrArg (fun γ : C(unitInterval, Y.space V) => γ t) h
  · rintro ⟨⟨x, γ⟩, h0, h1⟩
    have hq := Topology.IsQuotientMap.of_surjective_continuous Sphere.surjective_intervalQuotient
      Sphere.intervalQuotient.continuous
    have hx : x = X.base V := Subsingleton.elim _ _
    have h0' : γ 0 = Y.base V := by rw [h0, hx, f.map_base]
    have hγ : Function.FactorsThrough γ Sphere.intervalQuotient := fun s t hst => by
      rcases Sphere.intervalQuotient_eq_iff hst with rfl | ⟨hs, ht⟩
      · rfl
      · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp only [h0', h1]
    have hl := hq.lift_comp γ hγ
    refine ⟨⟨hq.lift γ hγ, ?_⟩, Subtype.ext (Prod.ext hx.symm hl)⟩
    rw [← Sphere.intervalQuotient_zero, ← ContinuousMap.comp_apply, hl, h0']

/-- The cofibre of a map out of a spectrum with one point at each level: `inl` is an isomorphism
(`Spectrum.MappingCone.universal` with the constant null-homotopy). -/
theorem Spectrum.MappingCone.isIso_inl {g E : Spectrum.{u, v} A}
    [∀ V, Subsingleton (g.obj.space V)] {j : g ⟶ E} (Cj : Spectrum.MappingCone j) :
    IsIso Cj.inl := by
  let H : Prespectrum.Homotopy (j ≫ 𝟙 E).hom (Prespectrum.constHom g.obj E.obj) :=
    { map := fun V => ContinuousMap.const _ (E.obj.base V)
      map_base := fun _ _ => rfl
      map_structureMap := fun V W h _ p => (E.obj.structureMap_base V W h p.2).symm
      map_zero := fun V x => by
        rw [Subsingleton.elim x (g.obj.base V)]
        exact ((j ≫ 𝟙 E).hom.map_base V).symm
      map_one := fun _ _ => rfl }
  obtain ⟨φ, ⟨hφ, hφc⟩, -⟩ := Cj.universal E (𝟙 E) H
  refine ⟨φ, hφ, ?_⟩
  obtain ⟨ψ, -, hψ⟩ := Cj.universal Cj.spectrum Cj.inl Cj.cone
  have key : ∀ V t x, (Cj.cone.map V (t, x)) = Cj.spectrum.obj.base V := fun V t x => by
    rw [Subsingleton.elim x (g.obj.base V)]
    exact Cj.cone.map_base V t
  rw [hψ (φ ≫ Cj.inl) ⟨by rw [← Category.assoc, hφ, Category.id_comp], fun V t x => ?_⟩,
    hψ (𝟙 _) ⟨Category.comp_id _, fun _ _ _ => rfl⟩]
  show Cj.inl.hom.map V (φ.hom.map V _) = _
  rw [hφc, key]
  exact Cj.inl.hom.map_base V

/-- `ΩY → p → b` is the constant map: the loops land over the basepoint of `b`. -/
theorem Prespectrum.loopSpaceToFiber_comp_fiberι {Y b : Prespectrum.{u, v} A} (f : b ⟶ Y) :
    Prespectrum.loopSpaceToFiber f ≫ Prespectrum.fiberι f = Prespectrum.constHom _ _ := by
  apply Prespectrum.Hom.ext
  funext V
  ext δ
  rfl

/-- `ΩY → p` is injective at every level: a based loop is recovered from its path `δ ∘ e`. -/
theorem Prespectrum.injective_loopSpaceToFiber {Y b : Prespectrum.{u, v} A} (f : b ⟶ Y) (V : A) :
    Function.Injective ((Prespectrum.loopSpaceToFiber f).map V) := by
  intro δ δ' hδ
  have h := congrArg (fun q => q.1.2) hδ
  refine Subtype.ext (ContinuousMap.ext fun y => ?_)
  obtain ⟨t, rfl⟩ := Sphere.surjective_intervalQuotient y
  exact congrArg (fun γ : C(unitInterval, Y.space V) => γ t) h

/-- Exactness of `ΩY → p → b` at `p`: a point of `p` comes from `ΩY` iff it lies over `∗`. -/
theorem Prespectrum.exists_loopSpaceToFiber_iff {Y b : Prespectrum.{u, v} A} (f : b ⟶ Y) (V : A)
    (q : (Prespectrum.fiber f).space V) :
    (∃ δ, (Prespectrum.loopSpaceToFiber f).map V δ = q) ↔ q.1.1 = b.base V := by
  constructor
  · rintro ⟨δ, rfl⟩
    rfl
  · obtain ⟨⟨x, γ⟩, h0, h1⟩ := q
    rintro (rfl : x = b.base V)
    have hq := Topology.IsQuotientMap.of_surjective_continuous Sphere.surjective_intervalQuotient
      Sphere.intervalQuotient.continuous
    have h0' : γ 0 = Y.base V := by rw [h0, f.map_base]
    have hγ : Function.FactorsThrough γ Sphere.intervalQuotient := fun s t hst => by
      rcases Sphere.intervalQuotient_eq_iff hst with rfl | ⟨hs, ht⟩
      · rfl
      · rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp only [h0', h1]
    have hl := hq.lift_comp γ hγ
    refine ⟨⟨hq.lift γ hγ, ?_⟩, Subtype.ext (Prod.ext rfl hl)⟩
    rw [← Sphere.intervalQuotient_zero, ← ContinuousMap.comp_apply, hl, h0']

/-- The arrow `gl₁R → p` of (1.8) for a suspension `bgl₁R = Σ gl₁R`: `gl₁R → Ω bgl₁R → p` sends
`x` to `(∗, t ↦ η(x, e t))`. -/
theorem Prespectrum.toLoop_comp_loopSpaceToFiber_map {E : Spectrum.{u, v} A} (S : E.SuspensionObject)
    {b : Prespectrum.{u, v} A} (f : b ⟶ S.spectrum.obj) (V : A) (x : E.obj.space V) :
    ((S.toLoop ≫ Prespectrum.loopSpaceToFiber f).map V x).1 =
      (b.base V, ((S.unit.map V).curry x).comp Sphere.intervalQuotient) :=
  rfl

namespace UnitsSanity

/-- The indexing set `{ℝ}` in `U = ℝ`. -/
def lineIndexing : IndexingSet ℝ where
  carrier := {⊤}
  finiteDimensional_of_mem _ _ := inferInstance
  exists_le _ _ := ⟨⊤, rfl, le_top⟩

theorem lineIndexing_eq_top (V : lineIndexing) : V.1 = ⊤ := V.2

instance (V W : lineIndexing) : Subsingleton ↥(W.1 ⊓ V.1ᗮ) := by
  have key : ∀ y : ℝ, y ∈ V.1ᗮ → y = 0 := by
    rw [lineIndexing_eq_top V, Submodule.top_orthogonal_eq_bot]
    exact fun y hy => (Submodule.mem_bot ℝ).1 hy
  exact ⟨fun a b => Subtype.ext ((key _ a.2.2).trans (key _ b.2.2).symm)⟩

instance (V W : lineIndexing) : DiscreteTopology (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := by
  have : Finite (OnePoint ↥(W.1 ⊓ V.1ᗮ)) := inferInstanceAs (Finite (Option _))
  infer_instance

/-- The prespectrum over `{ℝ}` with level a based space `(Z, z₀)`, `i_{ℝ,ℝ}(z, a) = z` for
`a ≠ ∞`. -/
def pointedPre (Z : Type) [TopologicalSpace Z] (z₀ : Z) : Prespectrum.{0, 0} lineIndexing where
  space _ := Z
  base _ := z₀
  structureMap V W _ :=
    ⟨fun p => OnePoint.elim p.2 z₀ fun _ => p.1, continuous_prod_of_discrete_right.2 fun a => by
      induction a using OnePoint.rec with
      | infty => exact continuous_const
      | coe a => exact continuous_id⟩
  structureMap_base _ _ _ a := by induction a using OnePoint.rec <;> rfl
  structureMap_infty _ _ _ _ := rfl
  structureMap_self _ _ := rfl
  structureMap_trans _ _ _ _ _ _ _ _ := rfl

end UnitsSanity

/-- There is a prespectrum `Y` with a level of two points over which `ΩY → p` is injective: the
source carries no second coordinate that the map could forget. -/
theorem Prespectrum.exists_loopSpaceToFiber_injective :
    ∃ (A : IndexingSet ℝ) (Y b : Prespectrum.{0, 0} A) (f : b ⟶ Y) (V : A),
      Nontrivial (Y.space V) ∧ Function.Injective ((Prespectrum.loopSpaceToFiber f).map V) :=
  ⟨UnitsSanity.lineIndexing, UnitsSanity.pointedPre Bool false,
    UnitsSanity.pointedPre Bool false, 𝟙 _, ⟨⊤, rfl⟩, inferInstanceAs (Nontrivial Bool),
    fun δ δ' hδ => Subtype.ext (ContinuousMap.ext fun y => by
      obtain ⟨t, rfl⟩ := Sphere.surjective_intervalQuotient y
      exact congrArg (fun γ : C(unitInterval, Bool) => γ t) (congrArg (fun q => q.1.2) hδ))⟩

end CoordinateFree
