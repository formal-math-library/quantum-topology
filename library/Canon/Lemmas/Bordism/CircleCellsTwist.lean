/-
The associator and unitor classes of the circle exclude twists.
-/
import Canon.Lemmas.Bordism.CircleCellsModels
import Canon.Lemmas.Bordism.ProductChart
import Canon.Lemmas.Bordism.TwistExclusion

/-!
# The classes which commute with the reflections exclude twists

The reflection of a surface glued from pairs of pants, discs and cylinders is the only map of
its form: on a cylinder it is fixed by its values on the boundary glued to the next piece.  So a
class which commutes with the reflections stops doing so after a twist about the waist.

## Main results

* `BordismB.IsPiecewiseMap.eq_associator_source`, `BordismB.IsPiecewiseMap.eq_associator_target`:
  the reflections of the two sides of an associator are unique.
* `BordismB.exists_twist_associator`, `BordismB.exists_twist_leftUnitor`,
  `BordismB.exists_twist_rightUnitor`: the twisted classes.
-/

open Set Function
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace BordismB

open TwoBordism (Class)
open Manifold (halfLineMk)

section Unique

variable {m : ℕ} {M N K K' : ClosedOrientedManifold m}

/-- A map which preserves a product structure is fixed by the points to which it carries the
outgoing boundary. -/
theorem IsFibrewise.eq_of_outCollar {S : BordismB M N} {τ υ : S.carrier → S.carrier}
    (h : IsFibrewise τ) (h' : IsFibrewise υ)
    (e : ∀ y y', τ (S.outCollar (halfLineMk 0, y)) = S.outCollar (halfLineMk 0, y') →
      υ (S.outCollar (halfLineMk 0, y)) = S.outCollar (halfLineMk 0, y')) : τ = υ := by
  obtain ⟨f, c, ρ, hc, -, -, -, h⟩ := h
  obtain ⟨f', c', ρ', hc', -, -, -, h'⟩ := h'
  obtain rfl := hc.map_eq hc'
  obtain rfl := hc.chart_eq hc'
  have hz : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
  have c1 : ∀ x, S.outCollar (halfLineMk 0, f x) = c (⟨1, by simp⟩, x) :=
    fun x => hc.2.2 _ x _ (by simp [hz])
  have hρ : ρ' = ρ := funext fun x => by
    have h1 := e (f x) (f (ρ x)) (by rw [c1, c1, h])
    rw [c1, c1, h'] at h1
    exact congrArg Prod.snd (c.injective h1)
  funext p
  obtain ⟨⟨u, x⟩, rfl⟩ : ∃ q, c q = p := c.surjective p
  rw [h, h', hρ]

/-- A map of a gluing is fixed by its second piece, if its first piece is fixed by its values on
the outgoing boundary. -/
theorem IsPiecewiseMap.eq_of_isGluing {W₁ : BordismB M K} {W₂ : BordismB K N} {X : BordismB M N}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (hX : IsGluing W₁ W₂ X j₁ j₂)
    {R₁ : (W₁.carrier → W₁.carrier) → Prop} {R₂ : (W₂.carrier → W₂.carrier) → Prop}
    {τ υ : X.carrier → X.carrier} (h : IsPiecewiseMap j₁ j₂ R₁ R₂ τ)
    (h' : IsPiecewiseMap j₁ j₂ R₁ R₂ υ)
    (h₁ : ∀ a b, R₁ a → R₁ b →
      (∀ y, a (W₁.outCollar (halfLineMk 0, y)) = b (W₁.outCollar (halfLineMk 0, y))) → a = b)
    (h₂ : ∀ a b, R₂ a → R₂ b → a = b) : τ = υ := by
  obtain ⟨a₁, a₂, r₁, r₂, e₁, e₂⟩ := h
  obtain ⟨b₁, b₂, s₁, s₂, g₁, g₂⟩ := h'
  obtain rfl := h₂ _ _ r₂ s₂
  have seam : ∀ y, j₁ (W₁.outCollar (halfLineMk 0, y)) = j₂ (W₂.inCollar (halfLineMk 0, y)) :=
    fun y => (hX.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  obtain rfl := h₁ _ _ r₁ s₁ fun y => hX.injective_left (by
    rw [← e₁, ← g₁, seam, e₂, g₂])
  funext x
  rcases (hX.range_union ▸ mem_univ x : x ∈ range j₁ ∪ range j₂) with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · rw [e₁, g₁]
  · rw [e₂, g₂]

/-- A map made of two maps is made of them in the other order. -/
theorem IsPiecewiseMap.symm {W₁ W₂ X : Type*} {j₁ : W₁ → X} {j₂ : W₂ → X}
    {R₁ : (W₁ → W₁) → Prop} {R₂ : (W₂ → W₂) → Prop} {τ : X → X}
    (h : IsPiecewiseMap j₁ j₂ R₁ R₂ τ) : IsPiecewiseMap j₂ j₁ R₂ R₁ τ :=
  let ⟨a, b, ha, hb, e₁, e₂⟩ := h
  ⟨b, a, hb, ha, e₂, e₁⟩

/-- On a disjoint union with a product, a map which is given on the other piece is fixed by its
values on the outgoing boundary. -/
theorem IsPiecewiseMap.eq_of_product {W : Type*} {P : BordismB M N} {C : BordismB K K'}
    {jw : W → P.carrier} {jc : C.carrier → P.carrier} (hjc : Injective jc)
    (hcov : ∀ p, p ∈ range jw ∪ range jc)
    (hout : ∀ z, ∃ y, jc (C.outCollar (halfLineMk 0, z)) = P.outCollar (halfLineMk 0, y))
    {a : W → W} {τ υ : P.carrier → P.carrier} (h : IsPiecewiseMap jw jc (· = a) IsFibrewise τ)
    (h' : IsPiecewiseMap jw jc (· = a) IsFibrewise υ)
    (e : ∀ y, τ (P.outCollar (halfLineMk 0, y)) = υ (P.outCollar (halfLineMk 0, y))) : τ = υ := by
  obtain ⟨a₁, a₂, rfl, r₂, e₁, e₂⟩ := h
  obtain ⟨b₁, b₂, s₁, s₂, g₁, g₂⟩ := h'
  obtain rfl : b₁ = a₁ := s₁
  obtain rfl := r₂.eq_of_outCollar s₂ fun z z' hz => hjc (by
    obtain ⟨y, hy⟩ := hout z
    rw [← g₂, hy, ← e, ← hy, e₂, hz])
  funext p
  rcases hcov p with ⟨p, rfl⟩ | ⟨q, rfl⟩
  · rw [e₁, g₁]
  · rw [e₂, g₂]

/-- A fibrewise map of the target is fixed by a map of the source, if isomorphisms of bordisms
carry one to the other. -/
theorem IsFibrewise.eq_of_isEquivariant {S T : BordismB M N} {a b : Class S T}
    {τ : S.carrier → S.carrier} {τ' υ' : T.carrier → T.carrier} (h : a.IsEquivariant τ τ')
    (h' : b.IsEquivariant τ υ') (hf : IsFibrewise τ') (hf' : IsFibrewise υ') : τ' = υ' := by
  obtain ⟨ψ, hψ, hcomm⟩ := h
  obtain ⟨χ, hχ, hcomm'⟩ := h'
  obtain ⟨P, hP, -⟩ := hψ.exists_eq_ofDiffeo
  obtain ⟨Q, hQ, -⟩ := hχ.exists_eq_ofDiffeo
  have hz : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
  have hout : ∀ (R : CollarDiffeo S T) y,
      R (S.outCollar (halfLineMk 0, y)) = T.outCollar (halfLineMk 0, y) := fun R y => by
    obtain ⟨ε, hε, h⟩ := R.outCollar
    exact h _ (by rw [hz]; exact hε)
  refine hf.eq_of_outCollar hf' fun y y' hy => ?_
  have hτ : τ (S.outCollar (halfLineMk 0, y)) = S.outCollar (halfLineMk 0, y') :=
    P.toDiffeomorph.injective (show P _ = P _ by rw [hout, hP, hcomm, ← hP, hout, hy])
  rw [← hout Q, hQ, ← hcomm', hτ, ← hQ, hout]

/-- A class which commutes with two maps stops commuting with them after a class which no
isomorphism commuting with the second map has. -/
theorem TwoBordism.Class.IsEquivariant.not_vcomp {S T : BordismB M N} {a : Class S T}
    {τ : S.carrier → S.carrier} {τ' : T.carrier → T.carrier} (h : a.IsEquivariant τ τ')
    {D : CollarDiffeo T T}
    (hD : ∀ g : CollarDiffeo T T, (∀ x, g (τ' x) = τ' (g x)) →
      Class.ofDiffeo g ≠ Class.ofDiffeo D) :
    ¬ (Class.vcomp a (Class.ofDiffeo D)).IsEquivariant τ τ' := by
  obtain ⟨ψ, ha, hψ⟩ := h
  obtain ⟨P, hP, rfl⟩ := ha.exists_eq_ofDiffeo
  rintro ⟨χ, hb, hχ⟩
  obtain ⟨Q, hQ, e⟩ := hb.exists_eq_ofDiffeo
  refine hD (P.symm.trans Q) (fun x => ?_) ?_
  · obtain ⟨p, rfl⟩ : ∃ p, P p = x := P.toDiffeomorph.surjective x
    rw [CollarDiffeo.trans_apply, CollarDiffeo.trans_apply, P.symm_apply_apply]
    have : τ' (P p) = P (τ p) := by rw [hP, hP, hψ]
    rw [this, P.symm_apply_apply, hQ, hQ, hχ]
  · rw [← Class.vcomp_ofDiffeo, ← e, Class.vcomp_ofDiffeo, Class.vcomp_ofDiffeo]
    exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => by simp)

end Unique

variable {M₁ N₁ M₂ N₂ M N : ClosedOrientedManifold 1} {W : BordismB M₁ N₁}
  {C : BordismB M₂ N₂}

/-- The reflection of a disjoint union of a piece with a given map and a cylinder on the right
is fixed by its values on the outgoing boundary. -/
theorem IsPiecewiseMap.eq_sum_right {a : W.carrier → W.carrier}
    {τ υ : (W.sum C).carrier → (W.sum C).carrier}
    (h : IsPiecewiseMap Sum.inl Sum.inr (· = a) IsFibrewise τ)
    (h' : IsPiecewiseMap Sum.inl Sum.inr (· = a) IsFibrewise υ)
    (e : ∀ y, τ ((W.sum C).outCollar (halfLineMk 0, y)) =
      υ ((W.sum C).outCollar (halfLineMk 0, y))) : τ = υ :=
  h.eq_of_product (jc := Sum.inr) Sum.inr_injective
    (by rintro (q | q); exacts [Or.inl ⟨q, rfl⟩, Or.inr ⟨q, rfl⟩]) (fun z => ⟨Sum.inr z, rfl⟩) h' e

/-- The reflection of a disjoint union of a cylinder on the left and a piece with a given map is
fixed by its values on the outgoing boundary. -/
theorem IsPiecewiseMap.eq_sum_left {a : W.carrier → W.carrier}
    {τ υ : (C.sum W).carrier → (C.sum W).carrier}
    (h : IsPiecewiseMap Sum.inr Sum.inl (· = a) IsFibrewise τ)
    (h' : IsPiecewiseMap Sum.inr Sum.inl (· = a) IsFibrewise υ)
    (e : ∀ y, τ ((C.sum W).outCollar (halfLineMk 0, y)) =
      υ ((C.sum W).outCollar (halfLineMk 0, y))) : τ = υ :=
  h.eq_of_product (jc := Sum.inl) Sum.inl_injective
    (by rintro (q | q); exacts [Or.inr ⟨q, rfl⟩, Or.inl ⟨q, rfl⟩]) (fun z => ⟨Sum.inl z, rfl⟩) h' e

section Twist

variable {V : BordismB (circle.sum circle) circle} {ιV : V.carrier → ℂ}
  {D : BordismB (ClosedOrientedManifold.empty 1) circle} {ιD : D.carrier → ℂ}
  {σ : V.carrier → V.carrier} {δ : D.carrier → D.carrier} {C : BordismB circle circle}
  {c : (Icc (0 : ℝ) 1 × circle.carrier) ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ C.carrier}

/-- The surface `(V ⊔ C) V` has at most one reflection. -/
theorem IsPiecewiseMap.eq_associator_source {X : BordismB ((circle.sum circle).sum circle) circle}
    {i₁ : (V.sum C).carrier → X.carrier} {i₂ : V.carrier → X.carrier}
    (hX : IsGluing (V.sum C) V X i₁ i₂) {τ υ : X.carrier → X.carrier}
    (h : IsPiecewiseMap i₁ i₂ (IsPiecewiseMap Sum.inl Sum.inr (· = σ) IsFibrewise) (· = σ) τ)
    (h' : IsPiecewiseMap i₁ i₂ (IsPiecewiseMap Sum.inl Sum.inr (· = σ) IsFibrewise) (· = σ) υ) :
    τ = υ :=
  h.eq_of_isGluing hX h' (fun _ _ r r' e => r.eq_sum_right r' e) fun _ _ r r' => r.trans r'.symm

/-- The surface `A ((C ⊔ V) V)` has at most one reflection. -/
theorem IsPiecewiseMap.eq_associator_target
    {A : BordismB ((circle.sum circle).sum circle) (circle.sum (circle.sum circle))}
    {Y : BordismB (circle.sum (circle.sum circle)) circle} {k₁ : (C.sum V).carrier → Y.carrier}
    {k₂ : V.carrier → Y.carrier} (hY : IsGluing (C.sum V) V Y k₁ k₂)
    {Z : BordismB ((circle.sum circle).sum circle) circle} {l₁ : A.carrier → Z.carrier}
    {l₂ : Y.carrier → Z.carrier} (hZ : IsGluing A Y Z l₁ l₂) {τ υ : Z.carrier → Z.carrier}
    (h : IsPiecewiseMap l₁ l₂ IsFibrewise
      (IsPiecewiseMap k₁ k₂ (IsPiecewiseMap Sum.inl Sum.inr IsFibrewise (· = σ)) (· = σ)) τ)
    (h' : IsPiecewiseMap l₁ l₂ IsFibrewise
      (IsPiecewiseMap k₁ k₂ (IsPiecewiseMap Sum.inl Sum.inr IsFibrewise (· = σ)) (· = σ)) υ) :
    τ = υ :=
  h.eq_of_isGluing hZ h' (fun _ _ r r' e => r.eq_of_outCollar r' fun y _ hy => (e y).symm.trans hy)
    fun _ _ r r' => r.eq_of_isGluing hY r' (fun _ _ s s' e => s.symm.eq_sum_left s'.symm e)
      fun _ _ s s' => s.trans s'.symm

/-- **A twisted associator is not one**: there is an isomorphism of the target whose mapping
cylinder carries every associator class to a class which is not one. -/
theorem exists_twist_associator_aux (hV : IsStandardPants V ιV)
    (hσ : ∀ p, ιV (σ p) = conj (ιV p)) (hC : IsProduct C id c)
    {A : BordismB ((circle.sum circle).sum circle) (circle.sum (circle.sum circle))}
    {ca : (Icc (0 : ℝ) 1 × ((circle.sum circle).sum circle).carrier)
      ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ A.carrier}
    (hA : IsProduct A (Equiv.sumAssoc circle.carrier circle.carrier circle.carrier) ca)
    {X : BordismB ((circle.sum circle).sum circle) circle} {i₁ : (V.sum C).carrier → X.carrier}
    {i₂ : V.carrier → X.carrier} (hX : IsGluing (V.sum C) V X i₁ i₂)
    {Y : BordismB (circle.sum (circle.sum circle)) circle} {k₁ : (C.sum V).carrier → Y.carrier}
    {k₂ : V.carrier → Y.carrier} (hY : IsGluing (C.sum V) V Y k₁ k₂)
    {Z : BordismB ((circle.sum circle).sum circle) circle} {l₁ : A.carrier → Z.carrier}
    {l₂ : Y.carrier → Z.carrier} (hZ : IsGluing A Y Z l₁ l₂) :
    ∃ T : CollarDiffeo Z Z, ∀ a : Class X Z,
      a.IsAssociatorClass σ i₁ i₂ Sum.inl Sum.inr l₁ l₂ k₁ k₂ Sum.inl Sum.inr →
      ¬ (Class.vcomp a (Class.ofDiffeo T)).IsAssociatorClass σ i₁ i₂ Sum.inl Sum.inr l₁ l₂ k₁ k₂
        Sum.inl Sum.inr := by
  obtain ⟨a₀, τ, τ', -, hτ, hτ', ι, cen, dir, hι, hcen, hy₀, hdir, hconj⟩ :=
    exists_isEquivariant_associator hV hσ hC hA hX hY hZ
  obtain ⟨T, hT⟩ := hι.exists_ofDiffeo_ne_of_commute (by norm_num)
    (fun y => by linarith [(hcen y).1]) (c := 13 / 48) (by norm_num) hy₀ hdir (fun y => (hcen y).2)
    hconj
  refine ⟨T, ?_⟩
  rintro a ⟨υ, υ', ha, hυ, hυ'⟩ ⟨η, η', hb, hη, hη'⟩
  obtain rfl := hτ.eq_associator_source hX hυ
  obtain rfl := hτ.eq_associator_source hX hη
  obtain rfl := hτ'.eq_associator_target hY hZ hυ'
  obtain rfl := hτ'.eq_associator_target hY hZ hη'
  exact ha.not_vcomp hT hb

/-- **A twisted left unitor is not one.** -/
theorem exists_twist_leftUnitor_aux (hV : IsStandardPants V ιV)
    (hσ : ∀ p, ιV (σ p) = conj (ιV p)) (hD : IsStandardDisc D ιD)
    (hδ : ∀ p, ιD (δ p) = conj (ιD p)) (hC : IsProduct C id c)
    {L : BordismB ((ClosedOrientedManifold.empty 1).sum circle) circle}
    {cl : (Icc (0 : ℝ) 1 × ((ClosedOrientedManifold.empty 1).sum circle).carrier)
      ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ L.carrier}
    (hL : IsProduct L (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier circle.carrier) cl)
    {X : BordismB ((ClosedOrientedManifold.empty 1).sum circle) circle}
    {i₁ : (D.sum C).carrier → X.carrier} {i₂ : V.carrier → X.carrier}
    (hX : IsGluing (D.sum C) V X i₁ i₂) :
    ∃ T : CollarDiffeo L L, ∀ a : Class X L,
      a.IsUnitorClass σ δ i₁ i₂ Sum.inl Sum.inr →
      ¬ (Class.vcomp a (Class.ofDiffeo T)).IsUnitorClass σ δ i₁ i₂ Sum.inl Sum.inr := by
  obtain ⟨a₀, τ, τ', ha₀, hτ, hτ', ι, dir, hι, hdir, hconj⟩ :=
    exists_isEquivariant_leftUnitor hV hσ hD hδ hC hL hX
  obtain ⟨T, hT⟩ := hι.exists_ofDiffeo_ne_of_commute (by norm_num) (fun _ => by norm_num) (c := 0)
    le_rfl Complex.ofReal_zero.symm hdir (fun _ => le_rfl) hconj
  refine ⟨T, ?_⟩
  rintro a ⟨υ, υ', ha, hυ, hυ'⟩ ⟨η, η', hb, hη, hη'⟩
  obtain rfl := hτ.eq_of_isGluing hX hυ (fun _ _ r r' e => r.eq_sum_right r' e)
    fun _ _ r r' => r.trans r'.symm
  obtain rfl := hτ.eq_of_isGluing hX hη (fun _ _ r r' e => r.eq_sum_right r' e)
    fun _ _ r r' => r.trans r'.symm
  obtain rfl := IsFibrewise.eq_of_isEquivariant ha₀ ha hτ' hυ'
  obtain rfl := IsFibrewise.eq_of_isEquivariant ha₀ hb hτ' hη'
  exact ha.not_vcomp hT hb

/-- **A twisted right unitor is not one.** -/
theorem exists_twist_rightUnitor_aux (hV : IsStandardPants V ιV)
    (hσ : ∀ p, ιV (σ p) = conj (ιV p)) (hD : IsStandardDisc D ιD)
    (hδ : ∀ p, ιD (δ p) = conj (ιD p)) (hC : IsProduct C id c)
    {R : BordismB (circle.sum (ClosedOrientedManifold.empty 1)) circle}
    {cr : (Icc (0 : ℝ) 1 × (circle.sum (ClosedOrientedManifold.empty 1)).carrier)
      ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ (1 + 1)⟯ R.carrier}
    (hR : IsProduct R (Equiv.sumEmpty circle.carrier (ClosedOrientedManifold.empty 1).carrier) cr)
    {X : BordismB (circle.sum (ClosedOrientedManifold.empty 1)) circle}
    {i₁ : (C.sum D).carrier → X.carrier} {i₂ : V.carrier → X.carrier}
    (hX : IsGluing (C.sum D) V X i₁ i₂) :
    ∃ T : CollarDiffeo R R, ∀ a : Class X R,
      a.IsUnitorClass σ δ i₁ i₂ Sum.inr Sum.inl →
      ¬ (Class.vcomp a (Class.ofDiffeo T)).IsUnitorClass σ δ i₁ i₂ Sum.inr Sum.inl := by
  obtain ⟨a₀, τ, τ', ha₀, hτ, hτ', ι, dir, hι, hdir, hconj⟩ :=
    exists_isEquivariant_rightUnitor hV hσ hD hδ hC hR hX
  obtain ⟨T, hT⟩ := hι.exists_ofDiffeo_ne_of_commute (by norm_num) (fun _ => by norm_num) (c := 0)
    le_rfl Complex.ofReal_zero.symm hdir (fun _ => le_rfl) hconj
  refine ⟨T, ?_⟩
  rintro a ⟨υ, υ', ha, hυ, hυ'⟩ ⟨η, η', hb, hη, hη'⟩
  obtain rfl := hτ.eq_of_isGluing hX hυ (fun _ _ r r' e => r.eq_sum_left r' e)
    fun _ _ r r' => r.trans r'.symm
  obtain rfl := hτ.eq_of_isGluing hX hη (fun _ _ r r' e => r.eq_sum_left r' e)
    fun _ _ r r' => r.trans r'.symm
  obtain rfl := IsFibrewise.eq_of_isEquivariant ha₀ ha hτ' hυ'
  obtain rfl := IsFibrewise.eq_of_isEquivariant ha₀ hb hτ' hη'
  exact ha.not_vcomp hT hb

end Twist

section Transfer

open CategoryTheory Bicategory

variable {A' T T₁ T₂ : ClosedOrientedManifold 1} {W : BordismB T A'} {ι : W.carrier → ℂ}
  {σ : W.carrier → W.carrier} {E : ClosedOrientedManifold 1} {D : BordismB E A'}
  {κ : D.carrier → ℂ} {δ : D.carrier → D.carrier} {C : BordismB A' A'}

/-- In the general position of the cells of a bicategory, a twisted associator is not one. -/
theorem exists_twist_associator (hW : IsPantsModel W ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    (hC : ∃ c, IsProduct C id c) (hT : T = A'.sum A') (h₁ : T₁ = T.sum A')
    (h₂ : T₂ = A'.sum T) {R : BordismB T₁ T₂}
    (hR : IsProductOver R (Equiv.sumAssoc A'.carrier A'.carrier A'.carrier)) {P : BordismB T₁ T}
    {il : W.carrier → P.carrier} {ir : C.carrier → P.carrier}
    (hP : HEq P (W.sum C) ∧ HEq il (Sum.inl : W.carrier → W.carrier ⊕ C.carrier) ∧
      HEq ir (Sum.inr : C.carrier → W.carrier ⊕ C.carrier))
    {Q : BordismB T₂ T} {kl : C.carrier → Q.carrier} {kr : W.carrier → Q.carrier}
    (hQ : HEq Q (C.sum W) ∧ HEq kl (Sum.inl : C.carrier → C.carrier ⊕ W.carrier) ∧
      HEq kr (Sum.inr : W.carrier → C.carrier ⊕ W.carrier))
    {X : BordismB T₁ A'} {i₁ : P.carrier → X.carrier} {i₂ : W.carrier → X.carrier}
    (hX : IsGluing P W X i₁ i₂) {Y : BordismB T₂ A'} {k₁ : Q.carrier → Y.carrier}
    {k₂ : W.carrier → Y.carrier} (hY : IsGluing Q W Y k₁ k₂) {Z : BordismB T₁ A'}
    {l₁ : R.carrier → Z.carrier} {l₂ : Y.carrier → Z.carrier} (hZ : IsGluing R Y Z l₁ l₂) :
    ∃ D' : CollarDiffeo Z Z, ∀ a : Class X Z, a.IsAssociatorClass σ i₁ i₂ il ir l₁ l₂ k₁ k₂ kl kr →
      ¬ (Class.vcomp a (Class.ofDiffeo D')).IsAssociatorClass σ i₁ i₂ il ir l₁ l₂ k₁ k₂ kl kr := by
  obtain ⟨-, rfl, W₀, ι₀, hst, hWW, hιι⟩ := hW
  subst hT h₁ h₂
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain ⟨hP, hil, hir⟩ := hP
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hil
  obtain rfl := eq_of_heq hir
  obtain ⟨hQ, hkl, hkr⟩ := hQ
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hkl
  obtain rfl := eq_of_heq hkr
  obtain ⟨c, hc⟩ := hC
  obtain ⟨f, ca, hf, hRp⟩ := hR
  obtain rfl := eq_of_heq hf
  exact exists_twist_associator_aux hst hσ hc hRp hX hY hZ

/-- In the general position of the cells of a bicategory, a twisted left unitor is not one. -/
theorem exists_twist_leftUnitor (hW : IsPantsModel W ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    (hD : IsDiscModel D κ) (hδ : ∀ p, κ (δ p) = conj (κ p))
    (hC : ∃ c, IsProduct C id c) (hT : T = A'.sum A') (h₁ : T₁ = E.sum A')
    {L : BordismB T₁ A'}
    (hL : IsProductOver L (Equiv.emptySum (ClosedOrientedManifold.empty 1).carrier A'.carrier))
    {P : BordismB T₁ T} {il : D.carrier → P.carrier} {ir : C.carrier → P.carrier}
    (hP : HEq P (D.sum C) ∧ HEq il (Sum.inl : D.carrier → D.carrier ⊕ C.carrier) ∧
      HEq ir (Sum.inr : C.carrier → D.carrier ⊕ C.carrier))
    {X : BordismB T₁ A'} {i₁ : P.carrier → X.carrier} {i₂ : W.carrier → X.carrier}
    (hX : IsGluing P W X i₁ i₂) :
    ∃ D' : CollarDiffeo L L, ∀ a : Class X L, a.IsUnitorClass σ δ i₁ i₂ il ir →
      ¬ (Class.vcomp a (Class.ofDiffeo D')).IsUnitorClass σ δ i₁ i₂ il ir := by
  obtain ⟨-, rfl, W₀, ι₀, hst, hWW, hιι⟩ := hW
  obtain ⟨rfl, -, D₀, κ₀, hsd, hDD, hκκ⟩ := hD
  subst hT h₁
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain rfl := eq_of_heq hDD
  obtain rfl := eq_of_heq hκκ
  obtain ⟨hP, hil, hir⟩ := hP
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hil
  obtain rfl := eq_of_heq hir
  obtain ⟨c, hc⟩ := hC
  obtain ⟨f, cl, hf, hLp⟩ := hL
  obtain rfl := eq_of_heq hf
  exact exists_twist_leftUnitor_aux hst hσ hsd hδ hc hLp hX

/-- In the general position of the cells of a bicategory, a twisted right unitor is not one. -/
theorem exists_twist_rightUnitor (hW : IsPantsModel W ι) (hσ : ∀ p, ι (σ p) = conj (ι p))
    (hD : IsDiscModel D κ) (hδ : ∀ p, κ (δ p) = conj (κ p))
    (hC : ∃ c, IsProduct C id c) (hT : T = A'.sum A') (h₁ : T₁ = A'.sum E)
    {L : BordismB T₁ A'}
    (hL : IsProductOver L (Equiv.sumEmpty A'.carrier (ClosedOrientedManifold.empty 1).carrier))
    {P : BordismB T₁ T} {il : C.carrier → P.carrier} {ir : D.carrier → P.carrier}
    (hP : HEq P (C.sum D) ∧ HEq il (Sum.inl : C.carrier → C.carrier ⊕ D.carrier) ∧
      HEq ir (Sum.inr : D.carrier → C.carrier ⊕ D.carrier))
    {X : BordismB T₁ A'} {i₁ : P.carrier → X.carrier} {i₂ : W.carrier → X.carrier}
    (hX : IsGluing P W X i₁ i₂) :
    ∃ D' : CollarDiffeo L L, ∀ a : Class X L, a.IsUnitorClass σ δ i₁ i₂ ir il →
      ¬ (Class.vcomp a (Class.ofDiffeo D')).IsUnitorClass σ δ i₁ i₂ ir il := by
  obtain ⟨-, rfl, W₀, ι₀, hst, hWW, hιι⟩ := hW
  obtain ⟨rfl, -, D₀, κ₀, hsd, hDD, hκκ⟩ := hD
  subst hT h₁
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  obtain rfl := eq_of_heq hDD
  obtain rfl := eq_of_heq hκκ
  obtain ⟨hP, hil, hir⟩ := hP
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hil
  obtain rfl := eq_of_heq hir
  obtain ⟨c, hc⟩ := hC
  obtain ⟨f, cl, hf, hLp⟩ := hL
  obtain rfl := eq_of_heq hf
  exact exists_twist_rightUnitor_aux hst hσ hsd hδ hc hLp hX

end Transfer

/-- A standard model of a pair of pants is injective. -/
theorem IsPantsModel.injective {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {ι : W.carrier → ℂ} (h : IsPantsModel W ι) : Injective ι := by
  obtain ⟨rfl, rfl, W₀, ι₀, hst, hWW, hιι⟩ := h
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hιι
  exact hst.1.1

/-- A standard model of a disc is injective. -/
theorem IsDiscModel.injective {M N : ClosedOrientedManifold 1} {W : BordismB M N}
    {κ : W.carrier → ℂ} (h : IsDiscModel W κ) : Injective κ := by
  obtain ⟨rfl, rfl, W₀, κ₀, hst, hWW, hκκ⟩ := h
  obtain rfl := eq_of_heq hWW
  obtain rfl := eq_of_heq hκκ
  exact hst.1.1

namespace BordismBicat

open CategoryTheory Bicategory

/-- **The cells of the circle exclude twists**: in the bordism bicategory, for models of a pair of
pants and of a disc there are invertible classes of 2-cells after which the associator and the
two unitors of any cells of the circle are no longer such cells, whatever the other cells. -/
theorem exists_twist_isCircleCells {A : (BordismBicat 1).carrier}
    {m : (BordismBicat 1).monoidal.tensorObj A A ⟶ A} {ι : m.carrier → ℂ}
    (hm : IsPantsModel m ι) {u : (BordismBicat 1).monoidal.tensorUnit.unit ⟶ A}
    {κ : u.carrier → ℂ} (hu : IsDiscModel u κ) :
    ∃ (t : (BordismBicat 1).monoidal.assocApp A A A ≫
          (BordismBicat 1).monoidal.tensorHom (𝟙 A) m ≫ m ⟶
        (BordismBicat 1).monoidal.assocApp A A A ≫
          (BordismBicat 1).monoidal.tensorHom (𝟙 A) m ≫ m)
      (tl : (BordismBicat 1).monoidal.tensorUnit.lApp A ⟶
        (BordismBicat 1).monoidal.tensorUnit.lApp A)
      (tr : (BordismBicat 1).monoidal.tensorUnit.rApp A ⟶
        (BordismBicat 1).monoidal.tensorUnit.rApp A),
      (∃ ψ, t.IsMappingCylinder ψ) ∧ (∃ ψ, tl.IsMappingCylinder ψ) ∧
      (∃ ψ, tr.IsMappingCylinder ψ) ∧
      ∀ α l r β θ, (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α l r β θ → ∀ α' l' r' β' θ',
        ¬ (BordismBicat.monoidalCells 1).IsCircleCells m ι κ (α ≫ t) l' r' β' θ' ∧
        ¬ (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α' (l ≫ tl) r' β' θ' ∧
        ¬ (BordismBicat.monoidalCells 1).IsCircleCells m ι κ α' l' (r ≫ tr) β' θ' := by
  obtain ⟨σ, hσ⟩ := hm.exists_reflection
  obtain ⟨δ, hδ⟩ := hu.exists_reflection
  obtain ⟨T, hT⟩ := exists_twist_associator hm hσ ((BordismBicat.monoidalCells 1).hom_id A)
    ((BordismBicat.monoidalCells 1).obj_tensor A A) ((BordismBicat.monoidalCells 1).obj_tensor _ A)
        ((BordismBicat.monoidalCells 1).obj_tensor A _)
        ((BordismBicat.monoidalCells 1).hom_assoc A A A).1
    ((BordismBicat.monoidalCells 1).hom_tensor m (𝟙 A))
        ((BordismBicat.monoidalCells 1).hom_tensor (𝟙 A) m)
    ((BordismBicat.monoidalCells 1).isGluing ((BordismBicat 1).monoidal.tensorHom m (𝟙 A)) m)
    ((BordismBicat.monoidalCells 1).isGluing ((BordismBicat 1).monoidal.tensorHom (𝟙 A) m) m)
    ((BordismBicat.monoidalCells 1).isGluing ((BordismBicat 1).monoidal.assocApp A A A)
      ((BordismBicat 1).monoidal.tensorHom (𝟙 A) m ≫ m))
  obtain ⟨U, hU⟩ := exists_twist_leftUnitor hm hσ hu hδ ((BordismBicat.monoidalCells 1).hom_id A)
    ((BordismBicat.monoidalCells 1).obj_tensor A A) ((BordismBicat.monoidalCells 1).obj_tensor _ A)
        ((BordismBicat.monoidalCells 1).hom_leftUnitor A).1
        ((BordismBicat.monoidalCells 1).hom_tensor u (𝟙 A))
    ((BordismBicat.monoidalCells 1).isGluing ((BordismBicat 1).monoidal.tensorHom u (𝟙 A)) m)
  obtain ⟨V, hV⟩ := exists_twist_rightUnitor hm hσ hu hδ ((BordismBicat.monoidalCells 1).hom_id A)
    ((BordismBicat.monoidalCells 1).obj_tensor A A) ((BordismBicat.monoidalCells 1).obj_tensor A _)
        ((BordismBicat.monoidalCells 1).hom_rightUnitor A).1
        ((BordismBicat.monoidalCells 1).hom_tensor (𝟙 A) u)
    ((BordismBicat.monoidalCells 1).isGluing ((BordismBicat 1).monoidal.tensorHom (𝟙 A) u) m)
  refine ⟨Class.ofDiffeo T, Class.ofDiffeo U, Class.ofDiffeo V,
    ⟨_, Class.isMappingCylinder_ofDiffeo _⟩, ⟨_, Class.isMappingCylinder_ofDiffeo _⟩,
    ⟨_, Class.isMappingCylinder_ofDiffeo _⟩, ?_⟩
  rintro α l r β θ ⟨-, -, σ', δ', hσ', hδ', hα, hl, hr, -⟩ α' l' r' β' θ'
  obtain rfl : σ = σ' := funext fun p => hm.injective ((hσ p).trans (hσ' p).symm)
  obtain rfl : δ = δ' := funext fun p => hu.injective ((hδ p).trans (hδ' p).symm)
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨-, -, σ', δ', hσ'', hδ'', hα', hl', hr', -⟩ <;>
    obtain rfl : σ = σ' := funext fun p => hm.injective ((hσ p).trans (hσ'' p).symm)
  · exact hT _ hα hα'
  · obtain rfl : δ = δ' := funext fun p => hu.injective ((hδ p).trans (hδ'' p).symm)
    exact hU _ hl hl'
  · obtain rfl : δ = δ' := funext fun p => hu.injective ((hδ p).trans (hδ'' p).symm)
    exact hV _ hr hr'

end BordismBicat

end BordismB
