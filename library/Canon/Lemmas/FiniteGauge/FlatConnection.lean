/-
The groupoid of the flat connections on a space, and its fibre product over a gluing of
bordisms.
-/
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Bordism.GluingGauge
import Canon.Lemmas.Covering.GaugeGroup
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# The groupoid of flat connections

The fields of a gauge theory with a discrete gauge group `Γ` on a space `X` are the flat
connections on the trivialised `Γ`-bundle over `X`, the path transports on `X` with values in
`Γ`; a gauge transformation is a function `k` from `X` to `Γ`, and it carries the transport
`ρ` to its gauge transform `ρ.gauge k`.  The flat connections and the gauge transformations
between them form a groupoid, and a continuous map gives the restriction functor.

When a bordism `Z` is glued from `X` and `X'` along a closed manifold `Y`, a flat connection
on `Z` is a flat connection on `X` and one on `X'` with a gauge transformation between their
restrictions to `Y`: the groupoid of `Z` is the fibre product of the groupoids of `X` and `X'`
over that of `Y`.

## Main definitions and results

* `FiniteGauge.FlatConnection X Γ`: the groupoid of the flat connections on `X`.
* `FiniteGauge.FlatConnection.comap Γ f`: the restriction functor along a continuous map.
* `FiniteGauge.FlatConnection.gluingSquare Γ h`: the two restrictions of the flat connections
  on a glued bordism, with the identity gauge transformation on the seam.
* `FiniteGauge.FlatConnection.isEquivalence_gluingSquare`: the functor from the flat
  connections on a glued bordism to the fibre product is an equivalence.
-/

open CategoryTheory Limits BordismB

universe u

noncomputable section

namespace BordismB.IsGluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- Two functions on the pieces of a gluing that agree on the seam are the restrictions of a
function on the glued bordism. -/
theorem exists_comp_eq (h : IsGluing W₁ W₂ X j₁ j₂) {A : Type*} (k₁ : W₁.carrier → A)
    (k₂ : W₂.carrier → A) (hk : ∀ y, k₁ (W₁.outEnd y) = k₂ (W₂.inEnd y)) :
    ∃ k : X.carrier → A, (∀ w, k (j₁ w) = k₁ w) ∧ ∀ w, k (j₂ w) = k₂ w := by
  classical
  have hx : ∀ x : X.carrier, x ∉ Set.range j₁ → ∃ w, j₂ w = x := fun x hx => by
    have hx' : x ∈ Set.range j₁ ∪ Set.range j₂ := h.range_union.symm ▸ Set.mem_univ x
    exact hx'.resolve_left hx
  refine ⟨fun x => if hx₁ : x ∈ Set.range j₁ then k₁ hx₁.choose else k₂ (hx x hx₁).choose,
    fun w => ?_, fun w => ?_⟩
  · have hw : j₁ w ∈ Set.range j₁ := ⟨w, rfl⟩
    simp only [hw, dif_pos]
    rw [h.injective_left hw.choose_spec]
  · by_cases hw : j₂ w ∈ Set.range j₁
    · simp only [hw, dif_pos]
      obtain ⟨y, hy₁, hy₂⟩ := (h.eq_iff _ _).1 hw.choose_spec
      rw [hy₁, hy₂]
      exact hk y
    · simp only [hw, dif_neg, not_false_eq_true]
      rw [h.injective_right (hx _ hw).choose_spec]

end BordismB.IsGluing

namespace FiniteGauge

/-- A flat connection on the trivialised `Γ`-bundle over `X`: a path transport on `X` with
values in `Γ`, as an object of the groupoid whose morphisms are the gauge transformations. -/
structure FlatConnection (X : Type) [TopologicalSpace X] (Γ : Type u) [Group Γ] where
  /-- The path transport of the connection. -/
  transport : PathTransport X Γ

namespace FlatConnection

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {Γ : Type u} [Group Γ]

/-- A gauge transformation from the flat connection `ρ` to the flat connection `ρ'`: a
function `k` from the space to the group whose gauge transform of `ρ` is `ρ'`, so that the
transport of a path from `x` to `y` in `ρ'` is `(k x)⁻¹ * g * k y`, for its transport `g` in
`ρ`. -/
@[ext]
structure Hom (ρ ρ' : FlatConnection X Γ) where
  /-- The function of the gauge transformation. -/
  toFun : X → Γ
  /-- The gauge transform of the source is the target. -/
  gauge_eq : ρ.transport.gauge toFun = ρ'.transport

/-- The flat connections on a space and the gauge transformations between them form a
groupoid: gauge transformations are composed by the pointwise product. -/
instance groupoid : Groupoid (FlatConnection X Γ) where
  Hom := Hom
  id ρ := ⟨fun _ => 1, ρ.transport.gauge_one⟩
  comp f g := ⟨fun x => f.toFun x * g.toFun x, by
    rw [← PathTransport.gauge_gauge, f.gauge_eq, g.gauge_eq]⟩
  id_comp _ := Hom.ext (funext fun _ => one_mul _)
  comp_id _ := Hom.ext (funext fun _ => mul_one _)
  assoc _ _ _ := Hom.ext (funext fun _ => mul_assoc _ _ _)
  inv f := ⟨fun x => (f.toFun x)⁻¹, by
    rw [← f.gauge_eq, PathTransport.gauge_gauge]
    simp only [mul_inv_cancel]
    exact PathTransport.gauge_one _⟩
  inv_comp _ := Hom.ext (funext fun _ => inv_mul_cancel _)
  comp_inv _ := Hom.ext (funext fun _ => mul_inv_cancel _)

/-- The function of the identity gauge transformation is constant with the value `1`. -/
@[simp]
theorem id_toFun (ρ : FlatConnection X Γ) (x : X) : Hom.toFun (𝟙 ρ) x = 1 :=
  rfl

/-- The function of a composite of gauge transformations is the pointwise product. -/
@[simp]
theorem comp_toFun {ρ ρ' ρ'' : FlatConnection X Γ} (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'') (x : X) :
    Hom.toFun (f ≫ g) x = Hom.toFun f x * Hom.toFun g x :=
  rfl

variable (Γ) in
/-- The restriction of flat connections and of gauge transformations along a continuous
map. -/
def comap (f : C(Y, X)) : FlatConnection X Γ ⥤ FlatConnection Y Γ where
  obj ρ := ⟨ρ.transport.comap f⟩
  map k := ⟨Hom.toFun k ∘ f, by
    rw [← PathTransport.comap_gauge, Hom.gauge_eq k]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The transport of the restriction of a flat connection. -/
@[simp]
theorem comap_obj_transport (f : C(Y, X)) (ρ : FlatConnection X Γ) :
    ((comap Γ f).obj ρ).transport = ρ.transport.comap f :=
  rfl

/-- The function of the restriction of a gauge transformation. -/
@[simp]
theorem comap_map_toFun (f : C(Y, X)) {ρ ρ' : FlatConnection X Γ} (k : ρ ⟶ ρ') (y : Y) :
    Hom.toFun ((comap Γ f).map k) y = Hom.toFun k (f y) :=
  rfl

/-- Restriction along a composite is the composite of the restrictions. -/
theorem comap_comp_comap {W : Type} [TopologicalSpace W] (f : C(Y, X)) (g : C(W, Y)) :
    comap Γ f ⋙ comap Γ g = comap Γ (f.comp g) :=
  rfl

section Gluing

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {Z : BordismB M P} {j₁ : W₁.carrier → Z.carrier} {j₂ : W₂.carrier → Z.carrier}

/-- The restriction of a flat connection on a glued bordism to the incoming end is that of its
restriction to the first piece. -/
theorem comap_left_comap_inEnd (h : IsGluing W₁ W₂ Z j₁ j₂) :
    comap Γ h.left ⋙ comap Γ W₁.inEnd = comap Γ Z.inEnd := by
  rw [comap_comp_comap]
  exact congrArg (comap Γ) h.comp_inEnd_eq

/-- The restriction of a flat connection on a glued bordism to the outgoing end is that of
its restriction to the second piece. -/
theorem comap_right_comap_outEnd (h : IsGluing W₁ W₂ Z j₁ j₂) :
    comap Γ h.right ⋙ comap Γ W₂.outEnd = comap Γ Z.outEnd := by
  rw [comap_comp_comap]
  exact congrArg (comap Γ) h.right_comp_outEnd

variable (Γ) in
/-- The two restrictions of the flat connections on a glued bordism, to its two pieces, with
the identity gauge transformation between their restrictions to the seam. -/
def gluingSquare (h : IsGluing W₁ W₂ Z j₁ j₂) :
    CategoricalPullback.CatCommSqOver (comap Γ W₁.outEnd) (comap Γ W₂.inEnd)
      (FlatConnection Z.carrier Γ) where
  fst := comap Γ h.left
  snd := comap Γ h.right
  iso := NatIso.ofComponents
    (fun ρ => (Groupoid.isoEquivHom _ _).symm
      (⟨fun _ => 1, by
        rw [PathTransport.gauge_one]
        exact h.comap_left_comap_outEnd ρ.transport⟩ :
        (comap Γ W₁.outEnd).obj ((comap Γ h.left).obj ρ) ⟶
          (comap Γ W₂.inEnd).obj ((comap Γ h.right).obj ρ)))
    fun {ρ ρ'} k => Hom.ext (funext fun y => by
      change Hom.toFun k (j₁ (W₁.outEnd y)) * 1 = 1 * Hom.toFun k (j₂ (W₂.inEnd y))
      rw [mul_one, one_mul]
      exact congrArg (Hom.toFun k) (h.seam y))

/-- **Flat connections are local.**  The functor from the flat connections on a glued bordism
to the fibre product of the flat connections on its two pieces over those on the seam is an
equivalence: gauge transformations are determined by their restrictions, compatible gauge
transformations of the pieces glue, and two flat connections on the pieces with a gauge
transformation between their restrictions to the seam are the restrictions of a flat
connection on the glued bordism. -/
theorem isEquivalence_gluingSquare (h : IsGluing W₁ W₂ Z j₁ j₂) :
    ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback (comap Γ W₁.outEnd)
      (comap Γ W₂.inEnd) (FlatConnection Z.carrier Γ)).obj (gluingSquare Γ h)).IsEquivalence where
  faithful := ⟨fun {ρ ρ'} k k' hk => by
    have h₁ := congrArg (fun f => Hom.toFun (CategoricalPullback.Hom.fst f)) hk
    have h₂ := congrArg (fun f => Hom.toFun (CategoricalPullback.Hom.snd f)) hk
    exact Hom.ext (h.funext_of_left_of_right (fun w => congrFun h₁ w) fun w => congrFun h₂ w)⟩
  full := ⟨fun {ρ ρ'} f => by
    have hw := congrArg Hom.toFun f.w
    obtain ⟨k, hk₁, hk₂⟩ := h.exists_comp_eq (Hom.toFun f.fst) (Hom.toFun f.snd) fun y => by
      have := congrFun hw y
      change Hom.toFun f.fst (W₁.outEnd y) * 1 = 1 * Hom.toFun f.snd (W₂.inEnd y) at this
      rwa [mul_one, one_mul] at this
    have e₁ : (ρ.transport.gauge k).comap h.left = ρ'.transport.comap h.left := by
      rw [PathTransport.comap_gauge]
      have : k ∘ h.left = Hom.toFun f.fst := funext hk₁
      rw [this]
      exact Hom.gauge_eq f.fst
    have e₂ : (ρ.transport.gauge k).comap h.right = ρ'.transport.comap h.right := by
      rw [PathTransport.comap_gauge]
      have : k ∘ h.right = Hom.toFun f.snd := funext hk₂
      rw [this]
      exact Hom.gauge_eq f.snd
    refine ⟨⟨k, (h.existsUnique_pathTransport _ _
      (h.comap_left_comap_outEnd ρ'.transport)).unique ⟨e₁, e₂⟩ ⟨rfl, rfl⟩⟩, ?_⟩
    exact CategoricalPullback.hom_ext (Hom.ext (funext hk₁)) (Hom.ext (funext hk₂))⟩
  essSurj := ⟨fun T => by
    obtain ⟨ρ₁, ρ₂, φ⟩ := T
    have hφ : (ρ₁.transport.comap W₁.outEnd).gauge (Hom.toFun φ.hom) =
        ρ₂.transport.comap W₂.inEnd := Hom.gauge_eq φ.hom
    have hinj : Function.Injective W₁.outEnd := fun y y' hy =>
      (Prod.ext_iff.1 (W₁.injective_outCollar hy)).2
    let k : W₁.carrier → Γ := Function.extend W₁.outEnd (Hom.toFun φ.hom) 1
    have hk : k ∘ W₁.outEnd = Hom.toFun φ.hom := funext fun y => hinj.extend_apply _ _ y
    have h₁₂ : (ρ₁.transport.gauge k).comap W₁.outEnd = ρ₂.transport.comap W₂.inEnd := by
      rw [PathTransport.comap_gauge, hk]
      exact hφ
    refine ⟨⟨h.glue (ρ₁.transport.gauge k) ρ₂.transport h₁₂⟩, ⟨?_⟩⟩
    refine CategoricalPullback.mkIso
      ((Groupoid.isoEquivHom _ _).symm (⟨fun w => (k w)⁻¹, ?_⟩ :
        (comap Γ h.left).obj ⟨h.glue (ρ₁.transport.gauge k) ρ₂.transport h₁₂⟩ ⟶ ρ₁))
      ((Groupoid.isoEquivHom _ _).symm (⟨fun _ => 1, ?_⟩ :
        (comap Γ h.right).obj ⟨h.glue (ρ₁.transport.gauge k) ρ₂.transport h₁₂⟩ ⟶ ρ₂)) ?_
    · change ((h.glue (ρ₁.transport.gauge k) ρ₂.transport h₁₂).comap h.left).gauge _ = _
      rw [h.glue_comap_left, PathTransport.gauge_gauge]
      simp only [mul_inv_cancel]
      exact PathTransport.gauge_one _
    · change ((h.glue (ρ₁.transport.gauge k) ρ₂.transport h₁₂).comap h.right).gauge _ = _
      rw [h.glue_comap_right, PathTransport.gauge_one]
    · refine Hom.ext (funext fun y => ?_)
      change (k (W₁.outEnd y))⁻¹ * Hom.toFun φ.hom y = 1 * 1
      rw [← hk, Function.comp_apply, inv_mul_cancel, mul_one]⟩

end Gluing

end FlatConnection

end FiniteGauge
