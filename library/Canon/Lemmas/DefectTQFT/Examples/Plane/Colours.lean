import Canon.Lemmas.DefectTQFT.Bord.Frontier
import Canon.Lemmas.DefectTQFT.Bord.IsoCofaces
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Colourings of the strata of index at most one

A colouring of a stratified complex gives each vertex of a stratum of index at most one a colour,
constant on each simplex of these strata.  On the realisation this is a locally constant function
of the union of these strata, so an isomorphism carries colourings along.  So does it carry the
product of weights given to the strata of index zero.

## Main definitions

* `DefectTQFT.ColourModel.Colouring P X`: the colourings.
* `DefectTQFT.ColourModel.Colouring.equivOfIso`: the bijection of an isomorphism.
* `DefectTQFT.ColourModel.pointWeight w P`: the product of the weights of the points.
-/

open Finset Topology

noncomputable section

universe u

namespace DefectTQFT.ColourModel

open StratifiedComplex

variable {n c c' : ℕ} {L : Fin (n + 1) → Type u} {P Q : StratifiedComplex L c}

/-- The simplex `s` lies in a stratum of index at most one. -/
def IsLow (P : StratifiedComplex L c) (s : Finset ℕ) : Prop :=
  ∃ x, P.label s = some x ∧ (x.1 : ℕ) ≤ 1

/-- Being low depends on the label alone. -/
theorem isLow_congr {R : StratifiedComplex L c'} {s t : Finset ℕ} (h : P.label s = R.label t) :
    IsLow P s ↔ IsLow R t := by
  simp only [IsLow, h]

/-- A low simplex is a simplex. -/
theorem IsLow.mem_faces {s : Finset ℕ} (h : IsLow P s) : s ∈ P.faces := by
  obtain ⟨x, hx, -⟩ := h
  rw [StratifiedComplex.mem_faces, hx]
  rfl

/-- A low vertex is a vertex. -/
theorem IsLow.mem_vertices {v : ℕ} (h : IsLow P {v}) : v ∈ P.vertices :=
  h.mem_faces

/-- The vertices of a low simplex are low where the frontier condition holds. -/
theorem IsLow.singleton (hP : P.Frontier) {s : Finset ℕ} (h : IsLow P s) {a : ℕ} (ha : a ∈ s) :
    IsLow P {a} := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1
    (P.isSome_of_subset h.mem_faces (singleton_subset_iff.2 ha) (singleton_nonempty a))
  obtain ⟨x, hx, hx1⟩ := h
  refine ⟨y, hy, ?_⟩
  rcases hP hx (singleton_subset_iff.2 ha) hy with rfl | hlt
  · exact hx1
  · have : (y.1 : ℕ) < x.1 := hlt
    omega

variable (P) in
/-- A colouring: a colour at each vertex, the default off the low vertices, that is constant on
each low simplex. -/
@[ext]
structure Colouring (X : Type) [Inhabited X] where
  /-- The colour of a vertex. -/
  toFun : ℕ → X
  eq_default : ∀ v, ¬ IsLow P {v} → toFun v = default
  eq_of_mem : ∀ s, IsLow P s → ∀ a ∈ s, ∀ b ∈ s, toFun a = toFun b

namespace Colouring

variable {X : Type} [Inhabited X]

/-- Colourings that agree at the low vertices are equal. -/
theorem ext_low {f g : Colouring P X} (h : ∀ v, IsLow P {v} → f.toFun v = g.toFun v) : f = g :=
  Colouring.ext (funext fun v => by
    by_cases hv : IsLow P {v}
    · exact h v hv
    · rw [f.eq_default v hv, g.eq_default v hv])

instance [Finite X] : Finite (Colouring P X) :=
  Finite.of_injective (fun f (v : P.vertexFinset) => f.toFun v) fun _ _ h => ext_low fun v hv =>
    congrFun h ⟨v, subset_vertexFinset hv.mem_faces (mem_singleton_self v)⟩

/-- The colour at a point: that of the least vertex of its simplex. -/
def valueAt (f : Colouring P X) (z : P.Space) : X :=
  f.toFun ((P.support z.1).min' (nonempty_of_mem_faces z.2.2.2.1))

/-- At a point of a low stratum it is the colour of each vertex of its simplex. -/
theorem valueAt_eq (f : Colouring P X) {z : P.Space} (hz : IsLow P (P.support z.1)) {a : ℕ}
    (ha : a ∈ P.support z.1) : f.valueAt z = f.toFun a :=
  f.eq_of_mem _ hz _ (min'_mem _ _) a ha

/-- It is locally constant on the points of low strata. -/
theorem eventually_valueAt_eq (f : Colouring P X) (z : P.Space) :
    ∀ᶠ y in 𝓝 z, IsLow P (P.support y.1) → f.valueAt y = f.valueAt z := by
  have hm := min'_mem (P.support z.1) (nonempty_of_mem_faces z.2.2.2.1)
  set a := (P.support z.1).min' (nonempty_of_mem_faces z.2.2.2.1)
  obtain ⟨haV, ha⟩ := mem_filter.1 hm
  have hcont : Continuous fun y : P.Space => y.1 a :=
    (continuous_apply a).comp continuous_subtype_val
  filter_upwards [(isOpen_ne.preimage hcont).mem_nhds ha] with y hy hlow
  exact valueAt_eq f hlow (mem_filter.2 ⟨haV, hy⟩)

end Colouring

/-- The point at a vertex. -/
abbrev vertexPoint {v : ℕ} (hv : v ∈ P.vertices) : P.Space :=
  ⟨Pi.single v 1, single_mem_points hv⟩

/-- Its simplex is that vertex. -/
theorem support_vertexPoint {v : ℕ} (hv : v ∈ P.vertices) :
    P.support (vertexPoint hv).1 = {v} := by
  ext a
  simp only [StratifiedComplex.support, mem_filter, mem_singleton]
  refine ⟨fun h => by_contra fun ha => h.2 (Pi.single_eq_of_ne ha _), ?_⟩
  rintro rfl
  exact ⟨P.finite_vertices.mem_toFinset.2 hv, by simp⟩

namespace Colouring

variable {X : Type} [Inhabited X]

/-- An isomorphism keeps low points. -/
theorem isLow_iso (e : Iso P Q) (z : P.Space) :
    IsLow Q (Q.support (e.toHomeomorph z).1) ↔ IsLow P (P.support z.1) := by
  have h := e.labelAt_eq z
  rw [labelAt, labelAt] at h
  exact isLow_congr h

/-- Along the segment from a vertex of the simplex of a low point to the point the colour of the
image does not change. -/
theorem valueAt_iso_vertex (e : Iso P Q) (hP : P.Frontier) (f : Colouring Q X) (x : P.Space)
    (hx : IsLow P (P.support x.1)) {a : ℕ} (ha : a ∈ P.support x.1)
    (hav : a ∈ P.vertices) :
    f.valueAt (e.toHomeomorph (vertexPoint hav)) = f.valueAt (e.toHomeomorph x) := by
  set δ : ℕ → ℝ := Pi.single a 1
  have hδ : ∀ q, 0 ≤ δ q := fun q => by
    rcases eq_or_ne q a with rfl | hq <;> simp [δ, *]
  have hmem : ∀ t : unitInterval, (fun q => (1 - t.1) * δ q + t.1 * x.1 q) ∈ P.points := fun t => by
    refine mem_points_of_mem_faces x.2.2.2.1
      (fun q => add_nonneg (mul_nonneg (sub_nonneg.2 t.2.2) (hδ q)) (mul_nonneg t.2.1 (x.2.1 q)))
      (fun q hq => ?_) ?_
    · have hqa : q ≠ a := fun h => hq (h ▸ ha)
      simp [δ, hqa, eq_zero_of_support_subset x subset_rfl hq]
    · have hsum : ∑ q ∈ P.support x.1, x.1 q = 1 := sum_eq_one P x (filter_subset _ _) subset_rfl
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hsum, sum_pi_single' a (1 : ℝ) _, if_pos ha]
      ring
  let γ : unitInterval → P.Space := fun t => ⟨_, hmem t⟩
  have hγ : Continuous fun t => e.toHomeomorph (γ t) :=
    e.toHomeomorph.continuous.comp (Continuous.subtype_mk (continuous_pi fun q => by fun_prop) _)
  have h0 : γ 0 = vertexPoint hav := Subtype.ext (funext fun q => by simp [γ, δ])
  have h1 : γ 1 = x := Subtype.ext (funext fun q => by simp [γ])
  have hlow : ∀ t, IsLow P (P.support (γ t).1) := fun t => by
    rcases eq_or_ne t 0 with rfl | ht
    · rw [h0, support_vertexPoint]
      exact hx.singleton hP ha
    · have ht' : 0 < t.1 := lt_of_le_of_ne t.2.1 fun h => ht (Subtype.ext h.symm)
      have : P.support (γ t).1 = P.support x.1 := filter_congr fun q _ => by
        refine ⟨fun h hq => h ?_, fun h => (add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.2 t.2.2) (hδ q))
          (mul_pos ht' (lt_of_le_of_ne (x.2.1 q) (Ne.symm h)))).ne'⟩
        have hqa : q ≠ a := fun h' => (mem_filter.1 ha).2 (h' ▸ hq)
        simp [γ, δ, hqa, hq]
      rwa [this]
  have hg : IsLocallyConstant fun t => f.valueAt (e.toHomeomorph (γ t)) :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
      (hγ.continuousAt.eventually (f.eventually_valueAt_eq _)).mono fun y hy =>
        hy ((isLow_iso e _).2 (hlow y))
  have := hg.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ 1)
  rwa [h0, h1] at this

/-- A colouring read through an isomorphism. -/
def transport (e : Iso P Q) (hP : P.Frontier) (f : Colouring Q X) : Colouring P X where
  toFun v := open Classical in
    if h : IsLow P {v} then f.valueAt (e.toHomeomorph (vertexPoint h.mem_vertices)) else default
  eq_default v hv := dif_neg hv
  eq_of_mem s hs a ha b hb := by
    obtain ⟨x, hx⟩ := exists_support_eq hs.mem_faces
    rw [dif_pos (hs.singleton hP ha), dif_pos (hs.singleton hP hb),
      valueAt_iso_vertex e hP f x (hx ▸ hs) (hx ▸ ha) (hs.singleton hP ha).mem_vertices,
      valueAt_iso_vertex e hP f x (hx ▸ hs) (hx ▸ hb) (hs.singleton hP hb).mem_vertices]

/-- At a point the colouring read through an isomorphism has the colour of the image. -/
theorem valueAt_transport (e : Iso P Q) (hP : P.Frontier) (f : Colouring Q X) (z : P.Space)
    (hz : IsLow P (P.support z.1)) :
    (f.transport e hP).valueAt z = f.valueAt (e.toHomeomorph z) := by
  obtain ⟨a, ha⟩ := nonempty_of_mem_faces z.2.2.2.1
  rw [valueAt_eq _ hz ha]
  exact (dif_pos (hz.singleton hP ha)).trans (valueAt_iso_vertex e hP f z hz ha _)

/-- Where an isomorphism takes a low vertex to a vertex the colour is kept. -/
theorem transport_toFun (e : Iso P Q) (hP : P.Frontier) (f : Colouring Q X) {a b : ℕ}
    (ha : IsLow P {a})
    (h : (e.toHomeomorph (vertexPoint ha.mem_vertices)).1 = Pi.single b 1) :
    (f.transport e hP).toFun a = f.toFun b := by
  refine (dif_pos ha).trans (valueAt_eq f ((isLow_iso e _).2 ?_) ?_)
  · rwa [support_vertexPoint]
  · refine mem_filter.2 ⟨?_, by rw [h]; simp⟩
    by_contra hb
    have := (e.toHomeomorph (vertexPoint ha.mem_vertices)).2.2.1 b hb
    rw [h] at this
    simp at this

/-- An isomorphism gives a bijection of colourings. -/
def equivOfIso (e : Iso P Q) (hP : P.Frontier) (hQ : Q.Frontier) :
    Colouring Q X ≃ Colouring P X where
  toFun := transport e hP
  invFun := transport e.symm hQ
  left_inv f := ext_low fun v hv => by
    refine (dif_pos hv).trans ?_
    have hl : IsLow P (P.support (e.symm.toHomeomorph (vertexPoint hv.mem_vertices)).1) := by
      rw [isLow_iso, support_vertexPoint]
      exact hv
    rw [valueAt_transport e hP f _ hl]
    exact (congrArg f.valueAt (e.toHomeomorph.apply_symm_apply _)).trans
      (valueAt_eq f (by rwa [support_vertexPoint]) (by rw [support_vertexPoint]; simp))
  right_inv f := ext_low fun v hv => by
    refine (dif_pos hv).trans ?_
    have hl : IsLow Q (Q.support (e.toHomeomorph (vertexPoint hv.mem_vertices)).1) := by
      rw [isLow_iso, support_vertexPoint]
      exact hv
    rw [valueAt_transport e.symm hQ f _ hl]
    exact (congrArg f.valueAt (e.toHomeomorph.symm_apply_apply _)).trans
      (valueAt_eq f (by rwa [support_vertexPoint]) (by rw [support_vertexPoint]; simp))

end Colouring

section Weight

variable {R : Type*} [CommMonoid R] (w : L 0 → R)

/-- The weight of a label: that given to it for index zero and one otherwise. -/
def weightAt (o : Option (Σ i, L i)) : R :=
  o.elim 1 fun x => if h : x.1 = 0 then w (h ▸ x.2) else 1

theorem weightAt_zero (y : L 0) : weightAt w (some ⟨0, y⟩) = w y := by
  simp [weightAt]

theorem weightAt_of_ne {o : Option (Σ i, L i)} (h : ∀ y, o ≠ some ⟨0, y⟩) : weightAt w o = 1 := by
  rcases o with _ | ⟨i, y⟩
  · rfl
  · exact dif_neg fun hi => by
      dsimp only at hi
      subst hi
      exact h y rfl

/-- The product of the weights of the points. -/
def pointWeight (P : StratifiedComplex L c) : R :=
  ∏ v ∈ P.vertexFinset, weightAt w (P.label {v})

/-- The weight is invariant under isomorphism. -/
theorem pointWeight_eq_of_iso {P Q : StratifiedComplex L 0} (e : Iso P Q) :
    pointWeight w P = pointWeight w Q := by
  classical
  choose φ hto hinj hsurj _ using fun y : L 0 => e.exists_point_map (x := ⟨0, y⟩) rfl
  have hpt : ∀ {S : StratifiedComplex L 0} (v : ℕ), weightAt w (S.label {v}) ≠ 1 →
      ∃ y, S.label {v} = some ⟨0, y⟩ := fun {S} v h => by
    by_contra hne
    exact h (weightAt_of_ne w fun y hy => hne ⟨y, hy⟩)
  have hmem : ∀ {S : StratifiedComplex L 0} {v : ℕ} {x : Σ i, L i}, S.label {v} = some x →
      v ∈ S.vertexFinset := fun {S v x} h =>
    S.finite_vertices.mem_toFinset.2 (by show (S.label {v}).isSome; rw [h]; rfl)
  let Φ : ℕ → ℕ := fun v => if h : ∃ y, P.label {v} = some ⟨0, y⟩ then φ h.choose v else v
  have hΦ : ∀ {v y}, P.label {v} = some ⟨0, y⟩ → Φ v = φ y v := fun {v y} h => by
    have hex : ∃ y, P.label {v} = some ⟨0, y⟩ := ⟨y, h⟩
    have : hex.choose = y := by simpa using hex.choose_spec.symm.trans h
    simp only [Φ, dif_pos hex, this]
  refine prod_bij_ne_one (fun v _ _ => Φ v) ?_ ?_ ?_ ?_
  · intro v _ h
    obtain ⟨y, hy⟩ := hpt v h
    exact hmem ((hΦ hy).symm ▸ hto y v hy)
  · intro v _ h v' _ h' hvv
    obtain ⟨y, hy⟩ := hpt v h
    obtain ⟨y', hy'⟩ := hpt v' h'
    rw [hΦ hy, hΦ hy'] at hvv
    have hyy := (hto y v hy).symm.trans (hvv ▸ hto y' v' hy')
    obtain rfl : y = y' := eq_of_heq (Sigma.mk.inj (Option.some_inj.1 hyy)).2
    exact hinj y v v' hy hy' hvv
  · intro b _ h
    obtain ⟨y, hy⟩ := hpt b h
    obtain ⟨a, ha, hab⟩ := hsurj y b hy
    exact ⟨a, hmem ha, by rw [ha, ← hy]; exact h, (hΦ ha).trans hab⟩
  · intro v _ h
    obtain ⟨y, hy⟩ := hpt v h
    rw [hΦ hy, hy, hto y v hy]

end Weight

end DefectTQFT.ColourModel

end
