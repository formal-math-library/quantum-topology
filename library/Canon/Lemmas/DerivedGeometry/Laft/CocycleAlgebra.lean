import Canon.DerivedGeometry.SimplicialAlgebras
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ZMod.Basic

/-!
# A simplicial algebra with one class in every degree, and its truncations

Over the field with two elements the normalised cocycles of the simplices form simplicial
modules: a simplex of dimension `d` carries the functions on sets of vertices whose coboundary
vanishes, and they restrict along a map of vertices by zero on the sets where it is not
injective.  Those supported on sets of `i + 1` vertices are a model of the Eilenberg–MacLane
space in degree `i`.  Their square-zero extension of the field has one class in each degree
allowed; allowing the degrees up to a bound gives the truncations, with their projections.

## Main definitions

* `DerivedGeometry.CocycleAlgebra.algebra b`: the classes in the positive degrees up to `b`.
* `DerivedGeometry.CocycleAlgebra.stage`: the projections between them.
* `DerivedGeometry.CocycleAlgebra.tower`: the tower of animated algebras they give.
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace DerivedGeometry.CocycleAlgebra

/-- The field with two elements. -/
abbrev F₂ : Type := ZMod 2

section Coboundary

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

/-- The coboundary of a function on finite sets. -/
def coboundary (f : Finset α → F₂) (s : Finset α) : F₂ :=
  ∑ x ∈ s, f (s.erase x)

/-- Restriction along a map, zero on the sets where it is not injective. -/
def restrict (θ : α → β) (f : Finset β → F₂) (s : Finset α) : F₂ :=
  if (s.image θ).card = s.card then f (s.image θ) else 0

/-- Restriction along the identity. -/
theorem restrict_id (f : Finset α → F₂) : restrict id f = f :=
  funext fun s => by simp [restrict]

omit [DecidableEq α] in
/-- Restriction along a composite. -/
theorem restrict_comp (θ : β → γ) (ψ : α → β) (f : Finset γ → F₂) :
    restrict (θ ∘ ψ) f = restrict ψ (restrict θ f) := funext fun s => by
  have h₁ : (s.image (θ ∘ ψ)).card ≤ (s.image ψ).card := by
    rw [← Finset.image_image]; exact Finset.card_image_le
  have h₂ : (s.image ψ).card ≤ s.card := Finset.card_image_le
  simp only [restrict, Finset.image_image]
  by_cases h : (s.image ψ).card = s.card
  · rw [if_pos h, h]
  · rw [if_neg h, if_neg (by omega)]

/-- The coboundary of a restriction is the restriction of the coboundary. -/
theorem coboundary_restrict (θ : α → β) (f : Finset β → F₂) :
    coboundary (restrict θ f) = restrict θ (coboundary f) := funext fun s => by
  by_cases h : (s.image θ).card = s.card
  · have hi : Set.InjOn θ s := Finset.card_image_iff.1 h
    rw [restrict, if_pos h, coboundary, coboundary, Finset.sum_image hi]
    refine Finset.sum_congr rfl fun x hx => ?_
    have e : (s.erase x).image θ = (s.image θ).erase (θ x) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_erase]
      exact ⟨fun ⟨z, ⟨hz, hzs⟩, e⟩ => ⟨fun e' => hz (hi hzs hx (e.trans e')), z, hzs, e⟩,
        fun ⟨hy, z, hzs, e⟩ => ⟨z, ⟨fun e' => hy (by rw [← e, e']), hzs⟩, e⟩⟩
    rw [restrict, if_pos (Finset.card_image_iff.2 (hi.mono (Finset.erase_subset x s))), e]
  · obtain ⟨x, hx, y, hy, he, hne⟩ : ∃ x ∈ s, ∃ y ∈ s, θ x = θ y ∧ x ≠ y := by
      by_contra hc
      push Not at hc
      exact h (Finset.card_image_iff.2 fun a ha b hb e => hc a ha b hb e)
    rw [restrict, if_neg h, coboundary, Finset.sum_eq_add x y hne]
    · have e₁ : (s.erase x).image θ = s.image θ := by
        refine le_antisymm (Finset.image_subset_image (Finset.erase_subset x s)) fun z hz => ?_
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
        by_cases hwx : w = x
        · exact Finset.mem_image.2 ⟨y, Finset.mem_erase.2 ⟨hne.symm, hy⟩, by rw [hwx, he]⟩
        · exact Finset.mem_image.2 ⟨w, Finset.mem_erase.2 ⟨hwx, hw⟩, rfl⟩
      have e₂ : (s.erase y).image θ = s.image θ := by
        refine le_antisymm (Finset.image_subset_image (Finset.erase_subset y s)) fun z hz => ?_
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
        by_cases hwy : w = y
        · exact Finset.mem_image.2 ⟨x, Finset.mem_erase.2 ⟨hne, hx⟩, by rw [hwy, he]⟩
        · exact Finset.mem_image.2 ⟨w, Finset.mem_erase.2 ⟨hwy, hw⟩, rfl⟩
      rw [restrict, restrict, e₁, e₂, Finset.card_erase_of_mem hx, Finset.card_erase_of_mem hy]
      exact CharTwo.add_self_eq_zero _
    · intro z hz hzne
      rw [restrict, if_neg]
      intro hcard
      exact hne (Finset.card_image_iff.1 hcard (Finset.mem_erase.2 ⟨hzne.1.symm, hx⟩)
        (Finset.mem_erase.2 ⟨hzne.2.symm, hy⟩) he)
    · exact fun h' => absurd hx h'
    · exact fun h' => absurd hy h'

end Coboundary

/-- The numbers of vertices of the classes in positive degree up to `b`. -/
def Allowed (b : ℕ∞) (c : ℕ) : Prop :=
  2 ≤ c ∧ ((c - 1 : ℕ) : ℕ∞) ≤ b

instance (b : ℕ∞) (c : ℕ) : Decidable (Allowed b c) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The normalised cocycles of the simplex of dimension `d`, in the degrees allowed by `b`. -/
def cocycles (b : ℕ∞) (d : ℕ) : Submodule F₂ (Finset (Fin (d + 1)) → F₂) where
  carrier := {f | (∀ s, ¬Allowed b s.card → f s = 0) ∧ coboundary f = 0}
  add_mem' {f g} hf hg := ⟨fun s hs => by simp [hf.1 s hs, hg.1 s hs], funext fun s => by
    have h₁ := congrFun hf.2 s
    have h₂ := congrFun hg.2 s
    simp only [coboundary, Pi.add_apply, Finset.sum_add_distrib, Pi.zero_apply] at h₁ h₂ ⊢
    rw [h₁, h₂, add_zero]⟩
  zero_mem' := ⟨fun _ _ => rfl, funext fun _ => Finset.sum_eq_zero fun _ _ => rfl⟩
  smul_mem' r f hf := ⟨fun s hs => by simp [hf.1 s hs], funext fun s => by
    have h₁ := congrFun hf.2 s
    simp only [coboundary, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Pi.zero_apply] at h₁ ⊢
    rw [h₁, mul_zero]⟩

variable {b b' b'' : ℕ∞}

/-- Restriction of cocycles along a map of vertices. -/
def restrictLinear {d e : ℕ} (θ : Fin (e + 1) → Fin (d + 1)) :
    cocycles b d →ₗ[F₂] cocycles b e where
  toFun f := ⟨restrict θ f.1, fun s hs => by
      unfold restrict
      split_ifs with h
      · exact f.2.1 _ (h ▸ hs)
      · rfl,
    by rw [coboundary_restrict, f.2.2]; exact funext fun s => by simp [restrict]⟩
  map_add' f g := Subtype.ext (funext fun s => by
    change restrict θ (f.1 + g.1) s = restrict θ f.1 s + restrict θ g.1 s
    unfold restrict; split_ifs <;> simp)
  map_smul' r f := Subtype.ext (funext fun s => by
    change restrict θ (r • f.1) s = r * restrict θ f.1 s
    unfold restrict; split_ifs <;> simp)

/-- The cocycles cut down to the degrees allowed by `b'`. -/
def truncateLinear (b b' : ℕ∞) (d : ℕ) : cocycles b d →ₗ[F₂] cocycles b' d where
  toFun f := ⟨fun s => if Allowed b' s.card then f.1 s else 0, fun s hs => if_neg hs,
    funext fun s => by
      change (∑ x ∈ s, if Allowed b' (s.erase x).card then f.1 (s.erase x) else 0) = 0
      rw [Finset.sum_congr rfl (g := fun x => if Allowed b' (s.card - 1) then f.1 (s.erase x) else 0)
        fun x hx => by rw [Finset.card_erase_of_mem hx]]
      split_ifs
      · exact congrFun f.2.2 s
      · exact Finset.sum_const_zero⟩
  map_add' f g := Subtype.ext (funext fun s => by
    change (if _ then f.1 s + g.1 s else 0) =
      (if _ then f.1 s else 0) + (if _ then g.1 s else 0)
    split_ifs <;> simp)
  map_smul' r f := Subtype.ext (funext fun s => by
    change (if _ then r * f.1 s else 0) = r * (if _ then f.1 s else 0)
    split_ifs <;> simp)

variable (b) in
/-- The square-zero extension of the field by the cocycles. -/
def algebra : SimplicialObject (CommAlgCat.{0} F₂) where
  obj n := CommAlgCat.of F₂ (TrivSqZeroExt F₂ (cocycles b n.unop.len))
  map θ := CommAlgCat.ofHom (TrivSqZeroExt.map (restrictLinear θ.unop.toOrderHom))
  map_id n := by
    refine CommAlgCat.hom_ext (R := F₂) ?_
    have e : restrictLinear (b := b) (𝟙 n : n ⟶ n).unop.toOrderHom = LinearMap.id :=
      LinearMap.ext fun f => Subtype.ext (restrict_id f.1)
    rw [CommAlgCat.hom_ofHom, e, TrivSqZeroExt.map_id]
    rfl
  map_comp {l m n} θ ψ := by
    refine CommAlgCat.hom_ext (R := F₂) ?_
    have e : restrictLinear (b := b) (θ ≫ ψ).unop.toOrderHom =
        (restrictLinear ψ.unop.toOrderHom).comp (restrictLinear θ.unop.toOrderHom) :=
      LinearMap.ext fun f => Subtype.ext
        (restrict_comp θ.unop.toOrderHom ψ.unop.toOrderHom f.1 :)
    rw [CommAlgCat.hom_ofHom, e, TrivSqZeroExt.map_comp_map]
    rfl

variable (b b') in
/-- The map that cuts down the degrees. -/
def truncate : algebra b ⟶ algebra b' where
  app n := CommAlgCat.ofHom (TrivSqZeroExt.map (truncateLinear b b' n.unop.len))
  naturality {m n} θ := by
    refine CommAlgCat.hom_ext (R := F₂) ?_
    change (TrivSqZeroExt.map _).comp (TrivSqZeroExt.map _) =
      (TrivSqZeroExt.map _).comp (TrivSqZeroExt.map _)
    rw [← TrivSqZeroExt.map_comp_map, ← TrivSqZeroExt.map_comp_map]
    refine congrArg TrivSqZeroExt.map (LinearMap.ext fun f => Subtype.ext (funext fun s => ?_))
    change (if Allowed b' s.card then restrict _ f.1 s else 0) =
      restrict _ (fun t => if Allowed b' t.card then f.1 t else 0) s
    unfold restrict
    by_cases h : (s.image θ.unop.toOrderHom).card = s.card
    · simp only [h, if_true]
    · rw [if_neg h, if_neg h, ite_self]

/-- Cutting down twice. -/
theorem truncate_comp (h : ∀ c, Allowed b c → Allowed b'' c → Allowed b' c) :
    truncate b b' ≫ truncate b' b'' = truncate b b'' := by
  ext n : 2
  change (TrivSqZeroExt.map (truncateLinear b' b'' n.unop.len)).comp
    (TrivSqZeroExt.map (truncateLinear b b' n.unop.len)) =
      TrivSqZeroExt.map (truncateLinear b b'' n.unop.len)
  refine TrivSqZeroExt.algHom_ext fun f => ?_
  refine (congrArg (TrivSqZeroExt.map (truncateLinear b' b'' n.unop.len))
    (TrivSqZeroExt.map_inr _ f)).trans ((TrivSqZeroExt.map_inr _ _).trans ?_)
  refine Eq.trans (congrArg TrivSqZeroExt.inr (Subtype.ext (funext fun s => ?_)))
    (TrivSqZeroExt.map_inr _ f).symm
  change (if Allowed b'' s.card then (if Allowed b' s.card then f.1 s else 0) else 0) = _
  by_cases h₂ : Allowed b'' s.card
  · by_cases h₁ : Allowed b' s.card
    · rw [if_pos h₂, if_pos h₁]
      exact (if_pos h₂).symm
    · rw [if_pos h₂, if_neg h₁]
      refine Eq.trans ?_ (if_pos h₂).symm
      exact (f.2.1 s fun hb => h₁ (h _ hb h₂)).symm
  · rw [if_neg h₂]
    exact (if_neg h₂).symm

variable (b) in
/-- Cutting down to the same degrees does nothing. -/
theorem truncate_self : truncate b b = 𝟙 _ := by
  ext n : 2
  change TrivSqZeroExt.map (truncateLinear b b n.unop.len) =
    AlgHom.id F₂ (TrivSqZeroExt F₂ (cocycles b n.unop.len))
  refine TrivSqZeroExt.algHom_ext fun f => ?_
  refine (TrivSqZeroExt.map_inr _ f).trans (congrArg TrivSqZeroExt.inr
    (Subtype.ext (funext fun s => ?_)))
  exact ite_eq_left_iff.2 fun hs => (f.2.1 s hs).symm

/-- The algebras with their projections to lower bounds. -/
def stage : ℕ∞ᵒᵖ ⥤ SimplicialObject (CommAlgCat.{0} F₂) where
  obj b := algebra b.unop
  map {c c'} _ := truncate c.unop c'.unop
  map_id b := truncate_self b.unop
  map_comp _ g :=
    (truncate_comp fun _ _ hc => ⟨hc.1, hc.2.trans (leOfHom g.unop)⟩).symm

/-- Bounds along the shape of a tower, `⊤` at the cone point and `f n` at the stage `n`. -/
def towerIndex {f : ℕ → ℕ∞} (hf : Monotone f) : WithInitial ℕᵒᵖ ⥤ ℕ∞ᵒᵖ :=
  WithInitial.lift hf.functor.op (Z := op ⊤) (fun _ => (homOfLE le_top).op) fun _ _ _ => rfl

/-- The stages with the given bounds, as a map of nerves. -/
def stageMap {f : ℕ → ℕ∞} (hf : Monotone f) :
    (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) ⟶
      nerve (SimplicialObject (CommAlgCat.{0} F₂)) where
  app d := ↾fun x : ComposableArrows (AsSmall.{1} (WithInitial ℕᵒᵖ)) d.unop.len =>
    x ⋙ AsSmall.down ⋙ towerIndex hf ⋙ stage
  naturality _ _ _ := rfl

/-- The diagram of animated algebras with the given bounds under the algebra without bound. -/
def towerOf {f : ℕ → ℕ∞} (hf : Monotone f) :
    (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) ⟶ animatedAlgebras F₂ :=
  stageMap hf ≫ animatedAlgebras.ofSimplicialAlgebraFunctor F₂

/-- The tower with the bounds `⊤, …, 2, 1, 0`. -/
abbrev tower : (nerve (AsSmall.{1} (WithInitial ℕᵒᵖ)) : SSet.{1}) ⟶ animatedAlgebras F₂ :=
  towerOf Nat.mono_cast

end DerivedGeometry.CocycleAlgebra

end
