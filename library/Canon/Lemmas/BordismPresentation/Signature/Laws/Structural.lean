/-
Maps of surfaces which extend to the bounding 3-manifolds, and their mapping cylinders.
-/
import Canon.Lemmas.Bordism.SignatureDisjointUnion
import Canon.Lemmas.BordismPresentation.Signature.Model.BoundingGluing

/-!
# Structural cells

A map of the surfaces of two 1-morphisms, over maps of the bounding surfaces of the ends, is
fillable when continuous maps of the bounding 3-manifolds in both directions extend it exactly.
Fillable maps compose, glue and add, and the maps of products are fillable; over identities of
the ends they are the maps which extend over the bounding 3-manifolds.  A representative of a
mapping cylinder is a segment times the surface.

## Main definitions

* `BordismPresentation.Signature.IsFillable f g Φ Ψ ψ`.

## Main results

* `IsFillable.refl`, `comp`, `glue`, `product`, `sum`, `isFillable_id_iff`.
* `exists_homeomorph_of_isMappingCylinder`.
-/

open scoped Manifold ContDiff
open Set Function Topology

noncomputable section

namespace BordismPresentation.Signature

open BordismB BordismB.CSig

variable {A B A' B' A'' B'' : Obj}

/-- The boundary point of `f` over each point of the surface and of the two bounding surfaces is
related by `R` to the boundary point of `g` over its image. -/
def BoundaryRelated (f : Hom A B) (g : Hom A' B') (Φ : A.bounding.carrier → A'.bounding.carrier)
    (Ψ : B.bounding.carrier → B'.bounding.carrier) (ψ : f.bordism.carrier → g.bordism.carrier)
    (R : f.bounding.carrier → g.bounding.carrier → Prop) : Prop :=
  (∀ p, R (f.boundaryIncl (f.inclIn p)) (g.boundaryIncl (g.inclIn (Φ p)))) ∧
    (∀ p, R (f.boundaryIncl (f.inclBordism p)) (g.boundaryIncl (g.inclBordism (ψ p)))) ∧
    ∀ p, R (f.boundaryIncl (f.inclOut p)) (g.boundaryIncl (g.inclOut (Ψ p)))

/-- The maps `Φ`, `Ψ` of the bounding surfaces of the ends and `ψ` of the surfaces are fillable:
continuous maps of the bounding 3-manifolds in both directions agree with them on the boundary. -/
def IsFillable (f : Hom A B) (g : Hom A' B') (Φ : A.bounding.carrier → A'.bounding.carrier)
    (Ψ : B.bounding.carrier → B'.bounding.carrier) (ψ : f.bordism.carrier → g.bordism.carrier) :
    Prop :=
  (∃ r, Continuous r ∧ BoundaryRelated f g Φ Ψ ψ fun a b => r a = b) ∧
    ∃ r, Continuous r ∧ BoundaryRelated f g Φ Ψ ψ fun a b => r b = a

/-- The identity is fillable. -/
theorem IsFillable.refl (f : Hom A B) : IsFillable f f id id id :=
  ⟨⟨id, continuous_id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩,
    ⟨id, continuous_id, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩

/-- Fillable maps compose. -/
theorem IsFillable.comp {f : Hom A B} {g : Hom A' B'} {k : Hom A'' B''}
    {Φ : A.bounding.carrier → A'.bounding.carrier} {Ψ : B.bounding.carrier → B'.bounding.carrier}
    {ψ : f.bordism.carrier → g.bordism.carrier}
    {Φ' : A'.bounding.carrier → A''.bounding.carrier}
    {Ψ' : B'.bounding.carrier → B''.bounding.carrier}
    {ψ' : g.bordism.carrier → k.bordism.carrier} (h : IsFillable f g Φ Ψ ψ)
    (h' : IsFillable g k Φ' Ψ' ψ') : IsFillable f k (Φ' ∘ Φ) (Ψ' ∘ Ψ) (ψ' ∘ ψ) := by
  obtain ⟨⟨r, hr, a₁, a₂, a₃⟩, ⟨s, hs, b₁, b₂, b₃⟩⟩ := h
  obtain ⟨⟨r', hr', a₁', a₂', a₃'⟩, ⟨s', hs', b₁', b₂', b₃'⟩⟩ := h'
  exact ⟨⟨r' ∘ r, hr'.comp hr, fun p => (congrArg r' (a₁ p)).trans (a₁' _),
      fun p => (congrArg r' (a₂ p)).trans (a₂' _), fun p => (congrArg r' (a₃ p)).trans (a₃' _)⟩,
    ⟨s ∘ s', hs.comp hs', fun p => (congrArg s (b₁' _)).trans (b₁ p),
      fun p => (congrArg s (b₂' _)).trans (b₂ p), fun p => (congrArg s (b₃' _)).trans (b₃ p)⟩⟩

/-- Fillable maps glue. -/
theorem IsFillable.glue {C C' : Obj} {f : Hom A B} {g : Hom B C} {h : Hom A C}
    {f' : Hom A' B'} {g' : Hom B' C'} {h' : Hom A' C'}
    {a₁ : f.bordism.carrier → h.bordism.carrier} {a₂ : g.bordism.carrier → h.bordism.carrier}
    {k₁ : f.bounding.carrier → h.bounding.carrier} {k₂ : g.bounding.carrier → h.bounding.carrier}
    {a₁' : f'.bordism.carrier → h'.bordism.carrier} {a₂' : g'.bordism.carrier → h'.bordism.carrier}
    {k₁' : f'.bounding.carrier → h'.bounding.carrier}
    {k₂' : g'.bounding.carrier → h'.bounding.carrier}
    (hh : f.IsGluing g h a₁ a₂ k₁ k₂) (hh' : f'.IsGluing g' h' a₁' a₂' k₁' k₂')
    {Φ : A.bounding.carrier → A'.bounding.carrier} {Ψ : B.bounding.carrier → B'.bounding.carrier}
    {Χ : C.bounding.carrier → C'.bounding.carrier} {p : f.bordism.carrier → f'.bordism.carrier}
    {q : g.bordism.carrier → g'.bordism.carrier} {m : h.bordism.carrier → h'.bordism.carrier}
    (hp : IsFillable f f' Φ Ψ p) (hq : IsFillable g g' Ψ Χ q) (hΨ : Surjective Ψ)
    (hm₁ : ∀ x, m (a₁ x) = a₁' (p x)) (hm₂ : ∀ x, m (a₂ x) = a₂' (q x)) :
    IsFillable h h' Φ Χ m := by
  obtain ⟨hS, hk, eI, eS₁, eS₂, eO⟩ := hh
  obtain ⟨hS', hk', eI', eS₁', eS₂', eO'⟩ := hh'
  have hc : IsClosedEmbedding k₁ := hk.1.1.isClosedEmbedding hk.2.1.1
  have hd : IsClosedEmbedding k₂ := hk.1.2.isClosedEmbedding hk.2.1.2
  have hc' : IsClosedEmbedding k₁' := hk'.1.1.isClosedEmbedding hk'.2.1.1
  have hd' : IsClosedEmbedding k₂' := hk'.1.2.isClosedEmbedding hk'.2.1.2
  obtain ⟨⟨r, hr, r₁, r₂, r₃⟩, ⟨s, hs, s₁, s₂, s₃⟩⟩ := hp
  obtain ⟨⟨r', hr', r₁', r₂', r₃'⟩, ⟨s', hs', s₁', s₂', s₃'⟩⟩ := hq
  obtain ⟨w, hw, hw₁, hw₂⟩ := exists_continuous_of_images hc hd continuous_id
    (fun x => hk.2.2.1.1.ge (mem_univ x)) (hc'.continuous.comp hr) (hd'.continuous.comp hr')
    fun a b hab => by
      obtain ⟨y, rfl, rfl⟩ := (hk.2.2.1.2 a b).1 hab
      exact (hk'.2.2.1.2 _ _).2 ⟨Ψ y, r₃ y, r₁' y⟩
  obtain ⟨v, hv, hv₁, hv₂⟩ := exists_continuous_of_images hc' hd' continuous_id
    (fun x => hk'.2.2.1.1.ge (mem_univ x)) (hc.continuous.comp hs) (hd.continuous.comp hs')
    fun a b hab => by
      obtain ⟨z, rfl, rfl⟩ := (hk'.2.2.1.2 a b).1 hab
      obtain ⟨y, rfl⟩ := hΨ z
      exact (hk.2.2.1.2 _ _).2 ⟨y, s₃ y, s₁' y⟩
  refine ⟨⟨w, hw, fun x => ?_, fun x => ?_, fun x => ?_⟩,
    ⟨v, hv, fun x => ?_, fun x => ?_, fun x => ?_⟩⟩
  · exact (hw₁ (h.boundaryIncl (h.inclIn x)) _ (eI x)).trans
      ((congrArg k₁' (r₁ x)).trans (eI' (Φ x)).symm)
  · rcases hS.exists_eq x with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [hm₁]
      exact (hw₁ (h.boundaryIncl (h.inclBordism (a₁ u))) _ (eS₁ u)).trans
        ((congrArg k₁' (r₂ u)).trans (eS₁' (p u)).symm)
    · rw [hm₂]
      exact (hw₂ (h.boundaryIncl (h.inclBordism (a₂ u))) _ (eS₂ u)).trans
        ((congrArg k₂' (r₂' u)).trans (eS₂' (q u)).symm)
  · exact (hw₂ (h.boundaryIncl (h.inclOut x)) _ (eO x)).trans
      ((congrArg k₂' (r₃' x)).trans (eO' (Χ x)).symm)
  · exact (hv₁ (h'.boundaryIncl (h'.inclIn (Φ x))) _ (eI' (Φ x))).trans
      ((congrArg k₁ (s₁ x)).trans (eI x).symm)
  · rcases hS.exists_eq x with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [hm₁]
      exact (hv₁ (h'.boundaryIncl (h'.inclBordism (a₁' (p u)))) _ (eS₁' (p u))).trans
        ((congrArg k₁ (s₂ u)).trans (eS₁ u).symm)
    · rw [hm₂]
      exact (hv₂ (h'.boundaryIncl (h'.inclBordism (a₂' (q u)))) _ (eS₂' (q u))).trans
        ((congrArg k₂ (s₂' u)).trans (eS₂ u).symm)
  · exact (hv₂ (h'.boundaryIncl (h'.inclOut (Χ x))) _ (eO' (Χ x))).trans
      ((congrArg k₂ (s₃' x)).trans (eO x).symm)

/-- The maps of two products are fillable. -/
theorem IsFillable.product {h : Hom A B} {h' : Hom A' B'}
    {Φ₀ : A.bounding.carrier → B.bounding.carrier} {Φ₁ : A'.bounding.carrier → B'.bounding.carrier}
    {c : Icc (0 : ℝ) 1 × A.manifold.carrier → h.bordism.carrier}
    {c' : Icc (0 : ℝ) 1 × A'.manifold.carrier → h'.bordism.carrier}
    (e : Icc (0 : ℝ) 1 × A.bounding.carrier ≃ₜ h.bounding.carrier)
    (e' : Icc (0 : ℝ) 1 × A'.bounding.carrier ≃ₜ h'.bounding.carrier)
    (he₀ : ∀ p, e (0, p) = h.boundaryIncl (h.inclIn p))
    (he₁ : ∀ p, e (1, p) = h.boundaryIncl (h.inclOut (Φ₀ p)))
    (hec : ∀ u y, e (u, A.bounding.outEnd y) = h.boundaryIncl (h.inclBordism (c (u, y))))
    (he₀' : ∀ p, e' (0, p) = h'.boundaryIncl (h'.inclIn p))
    (he₁' : ∀ p, e' (1, p) = h'.boundaryIncl (h'.inclOut (Φ₁ p)))
    (hec' : ∀ u y, e' (u, A'.bounding.outEnd y) = h'.boundaryIncl (h'.inclBordism (c' (u, y))))
    (hc : Surjective c) (hΦ₀ : Surjective Φ₀) (Φ : A.bounding.carrier ≃ₜ A'.bounding.carrier)
    {Ψ : B.bounding.carrier → B'.bounding.carrier} {φ : A.manifold.carrier → A'.manifold.carrier}
    (hφ : ∀ y, Φ (A.bounding.outEnd y) = A'.bounding.outEnd (φ y))
    (hΨ : ∀ p, Ψ (Φ₀ p) = Φ₁ (Φ p)) {ψ : h.bordism.carrier → h'.bordism.carrier}
    (hψ : ∀ u y, ψ (c (u, y)) = c' (u, φ y)) : IsFillable h h' Φ Ψ ψ := by
  refine ⟨⟨fun w => e' (Prod.map id Φ (e.symm w)),
      e'.continuous.comp ((continuous_id.prodMap Φ.continuous).comp e.symm.continuous),
      fun p => ?_, fun p => ?_, fun p => ?_⟩,
    ⟨fun w => e (Prod.map id Φ.symm (e'.symm w)),
      e.continuous.comp ((continuous_id.prodMap Φ.symm.continuous).comp e'.symm.continuous),
      fun p => ?_, fun p => ?_, fun p => ?_⟩⟩
  · show e' (Prod.map id Φ (e.symm (h.boundaryIncl (h.inclIn p)))) = _
    rw [← he₀, e.symm_apply_apply]
    exact he₀' (Φ p)
  · obtain ⟨⟨u, y⟩, rfl⟩ := hc p
    show e' (Prod.map id Φ (e.symm (h.boundaryIncl (h.inclBordism (c (u, y)))))) = _
    rw [← hec, e.symm_apply_apply, hψ, ← hec', ← hφ]
    rfl
  · obtain ⟨q, rfl⟩ := hΦ₀ p
    show e' (Prod.map id Φ (e.symm (h.boundaryIncl (h.inclOut (Φ₀ q))))) = _
    rw [← he₁, e.symm_apply_apply]
    exact (he₁' (Φ q)).trans (congrArg (fun p => h'.boundaryIncl (h'.inclOut p)) (hΨ q).symm)
  · show e (Prod.map id Φ.symm (e'.symm (h'.boundaryIncl (h'.inclIn (Φ p))))) = _
    rw [← he₀', e'.symm_apply_apply]
    exact (congrArg (fun p => e (0, p)) (Φ.symm_apply_apply p)).trans (he₀ p)
  · obtain ⟨⟨u, y⟩, rfl⟩ := hc p
    show e (Prod.map id Φ.symm (e'.symm (h'.boundaryIncl (h'.inclBordism (ψ (c (u, y))))))) = _
    rw [hψ, ← hec', e'.symm_apply_apply, ← hφ]
    exact (congrArg (fun p => e (u, p)) (Φ.symm_apply_apply _)).trans (hec u y)
  · obtain ⟨q, rfl⟩ := hΦ₀ p
    refine (congrArg (fun p => e (Prod.map id Φ.symm (e'.symm (h'.boundaryIncl (h'.inclOut p)))))
      (hΨ q)).trans ?_
    rw [← he₁', e'.symm_apply_apply]
    exact (congrArg (fun p => e (1, p)) (Φ.symm_apply_apply q)).trans (he₁ q)

/-- Fillable maps add. -/
theorem IsFillable.sum {A₂ B₂ A₂' B₂' : Obj} {f : Hom A B} {g : Hom A' B'} {f₂ : Hom A₂ B₂}
    {g₂ : Hom A₂' B₂'} {Φ : A.bounding.carrier → A'.bounding.carrier}
    {Ψ : B.bounding.carrier → B'.bounding.carrier} {ψ : f.bordism.carrier → g.bordism.carrier}
    {Φ₂ : A₂.bounding.carrier → A₂'.bounding.carrier}
    {Ψ₂ : B₂.bounding.carrier → B₂'.bounding.carrier}
    {ψ₂ : f₂.bordism.carrier → g₂.bordism.carrier} (h : IsFillable f g Φ Ψ ψ)
    (h₂ : IsFillable f₂ g₂ Φ₂ Ψ₂ ψ₂) :
    IsFillable (f.sum f₂) (g.sum g₂) (Sum.map Φ Φ₂) (Sum.map Ψ Ψ₂) (Sum.map ψ ψ₂) := by
  obtain ⟨⟨r, hr, a₁, a₂, a₃⟩, ⟨s, hs, b₁, b₂, b₃⟩⟩ := h
  obtain ⟨⟨r', hr', a₁', a₂', a₃'⟩, ⟨s', hs', b₁', b₂', b₃'⟩⟩ := h₂
  exact ⟨⟨Sum.map r r', hr.sumMap hr', Sum.rec (fun p => congrArg Sum.inl (a₁ p))
      fun p => congrArg Sum.inr (a₁' p), Sum.rec (fun p => congrArg Sum.inl (a₂ p))
      fun p => congrArg Sum.inr (a₂' p), Sum.rec (fun p => congrArg Sum.inl (a₃ p))
      fun p => congrArg Sum.inr (a₃' p)⟩,
    ⟨Sum.map s s', hs.sumMap hs', Sum.rec (fun p => congrArg Sum.inl (b₁ p))
      fun p => congrArg Sum.inr (b₁' p), Sum.rec (fun p => congrArg Sum.inl (b₂ p))
      fun p => congrArg Sum.inr (b₂' p), Sum.rec (fun p => congrArg Sum.inl (b₃ p))
      fun p => congrArg Sum.inr (b₃' p)⟩⟩

variable {f g : Hom A B}

/-- Over the identities of the ends, fillable maps are those which extend over the bounding
3-manifolds. -/
theorem isFillable_id_iff {ψ : f.bordism.carrier → g.bordism.carrier} :
    IsFillable f g id id ψ ↔ ExtendsOverBounding (f := f) (g := g) ψ :=
  Iff.rfl

/-- A bordism in the class of a mapping cylinder is a segment times the surface of the source,
the target read through the map of surfaces and the sides over the ends of the surface. -/
theorem exists_homeomorph_of_isMappingCylinder (x : TwoHom f g)
    {ψ : f.bordism.carrier → g.bordism.carrier}
    (hψ : (TwoBordism.Class.mk x.bordism).IsMappingCylinder ψ) :
    ∃ e : Icc (0 : ℝ) 1 × f.bordism.carrier ≃ₜ x.bordism.carrier, Surjective ψ ∧
      (∀ s, e (0, s) = x.bordism.sourceCollar (Manifold.halfLineMk 0, s)) ∧
      (∀ s, e (1, s) = x.bordism.targetCollar (Manifold.halfLineMk 0, ψ s)) ∧
      (∀ u y, e (u, f.bordism.inEnd y) =
        x.bordism.inCollar (Manifold.halfLineMk 0, (cylinderDiffeomorph A.manifold).symm (u, y))) ∧
      ∀ u y, e (u, f.bordism.outEnd y) =
        x.bordism.outCollar
          (Manifold.halfLineMk 0, (cylinderDiffeomorph B.manifold).symm (u, y)) := by
  obtain ⟨Ψ, hΨ, hin, hout, hΨψ, hc⟩ := hψ
  obtain ⟨ξ, -, ε, hε, hs, ht, hi, ho⟩ := TwoBordism.Class.mk_eq_mk_iff.1 hc.symm
  have h0 : ∀ {X : Type} (p : X), ((Manifold.halfLineMk 0, p) :
      EuclideanHalfSpace 1 × X).1.1 0 < ε := fun p =>
    Unoriented.BordismB.TwoBordism.halfLineMk_zero_lt hε p
  refine ⟨ξ.toHomeomorph, (funext hΨψ : ⇑Ψ = ψ) ▸ Ψ.surjective, fun s => ?_, fun s => ?_,
    fun u y => ?_, fun u y => ?_⟩
  · exact (congrArg ξ (cylinderInCollar_zero s).symm).trans (hs _ (h0 s))
  · refine (congrArg ξ ?_).trans (ht _ (h0 (ψ s)))
    show _ = cylinderOutCollar _ (Manifold.halfLineMk 0, Ψ.symm (ψ s))
    rw [← hΨψ s, Ψ.symm_apply_apply, cylinderOutCollar_zero]
  · refine (congrArg ξ ?_).trans (hi _ (h0 _))
    show _ = sideCollar f.bordism.inCollar
      (Manifold.halfLineMk 0,
        cylinderDiffeomorph A.manifold ((cylinderDiffeomorph A.manifold).symm (u, y)))
    rw [Diffeomorph.apply_symm_apply]
    rfl
  · refine (congrArg ξ ?_).trans (ho _ (h0 _))
    show _ = sideCollar f.bordism.outCollar
      (Manifold.halfLineMk 0,
        cylinderDiffeomorph B.manifold ((cylinderDiffeomorph B.manifold).symm (u, y)))
    rw [Diffeomorph.apply_symm_apply]
    rfl

end BordismPresentation.Signature
