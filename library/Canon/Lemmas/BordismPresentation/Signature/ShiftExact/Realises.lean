/-
The loops of generating objects realise the shifts of words and sentences.
-/
import Canon.Lemmas.Bordism.MonoidalCells
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Map
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.SeamHorizontal
import Canon.Lemmas.BordismPresentation.Signature.ShiftedUnion

/-!
# Realisation of shifts

If every integer function of the circles of a generating object is the shift of one of its
loops, then the loops realise every function of the circles of every word; if moreover every
component of the surface of a generating 1-morphism meets one of its ends, then the shifts of
every sentence realise every function of the components of its surface.  Indeed the tensor
product of two shifts of identities is the shift by the sum of the two functions, and the
surfaces of the structure words are products.

## Main results

* `BordismPresentation.Signature.IsSeamShift.tensor`.
* `BordismPresentation.Signature.realisesLoops_of_objects`.
* `BordismPresentation.Signature.realisesShifts_of_objects`.
-/

open scoped Manifold ContDiff CategoryTheory.Prod
open CategoryTheory Bicategory Set Function TopologicalSpace

noncomputable section

universe w v u₁ u

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism Planar

/-- Two maps whose images meet every component push functions onto all functions. -/
theorem exists_pushComponents_add_eq {A A' X : Type*} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace X] {k : A → X} (hk : Continuous k) {k' : A' → X} (hk' : Continuous k')
    (h : ∀ x, (∃ a, x ∈ connectedComponent (k a)) ∨ ∃ a, x ∈ connectedComponent (k' a))
    (r : ConnectedComponents X →₀ ℤ) :
    ∃ s t, pushComponents hk s + pushComponents hk' t = r := by
  have hmk := ConnectedComponents.continuous_coe (α := X)
  have hcover : range (ConnectedComponents.mk ∘ k) ∪ range (ConnectedComponents.mk ∘ k') =
      univ := by
    refine eq_univ_of_forall fun c => ?_
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases h x with ⟨a, ha⟩ | ⟨a, ha⟩
    exacts [Or.inl ⟨a, (ConnectedComponents.coe_eq_coe'.2 ha).symm⟩,
      Or.inr ⟨a, (ConnectedComponents.coe_eq_coe'.2 ha).symm⟩]
  obtain ⟨s, t, hst⟩ :=
    exists_mapDomain_add_eq (hmk.comp hk) (hmk.comp hk') hcover (pushComponents hmk r)
  refine ⟨s, t, Finsupp.mapDomain_injective (fun c c' e => ?_) (?_ :
    pushComponents hmk _ = pushComponents hmk r)⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c'
    have h' := ConnectedComponents.coe_eq_coe'.1 e
    rwa [connectedComponent_eq_singleton, mem_singleton_iff] at h'
  · rw [pushComponents_add, pushComponents_comp, pushComponents_comp]
    exact hst

/-- Every point of a product shares a component with a point of the incoming end. -/
theorem exists_mem_connectedComponent_inCollar {m : ℕ} {M N : ClosedOrientedManifold m}
    {S : BordismB M N} {α β : Type} {e : α → β} (h : IsProductOver S e) (p : S.carrier) :
    ∃ x, p ∈ connectedComponent (S.inCollar (Manifold.halfLineMk 0, x)) := by
  obtain ⟨f, c, -, -, hin, -⟩ := h
  obtain ⟨⟨t, x⟩, rfl⟩ := c.surjective p
  refine ⟨x, ?_⟩
  rw [hin (Manifold.halfLineMk 0) x ⟨0, by norm_num⟩
    (by simp [(halfLine_coord_eq_zero_iff (Manifold.halfLineMk 0)).2 rfl])]
  exact (isPreconnected_range (c.continuous.comp (Continuous.prodMk_left x))
    ).subset_connectedComponent ⟨_, rfl⟩ ⟨t, rfl⟩

variable {B : Bordism.ComponentwiseSignatureBordismBicategory}
  {a a' b b' : B.toSymMonBicat.carrier}

/-- The surface of a first tensor factor includes continuously. -/
theorem continuous_sumInl (f : a ⟶ b) (g : a' ⟶ b') : Continuous (B.cells.sumInl f g) :=
  (B.isTensorUnion.1 f g).2.1.2.2.1.1.contMDiff.continuous

/-- The surface of a second tensor factor includes continuously. -/
theorem continuous_sumInr (f : a ⟶ b) (g : a' ⟶ b') : Continuous (B.cells.sumInr f g) :=
  (B.isTensorUnion.1 f g).2.1.2.2.2.1.contMDiff.continuous

/-- **Tensor products of shifts.** -/
theorem IsSeamShift.tensor (hdet : ∀ A A', WeightsDetermine A A') {f : a ⟶ b} {g : a' ⟶ b'}
    {κ : f ⟶ f} {κ' : g ⟶ g} {s : ConnectedComponents (B.hom f).bordism.carrier →₀ ℤ}
    {t : ConnectedComponents (B.hom g).bordism.carrier →₀ ℤ} (hκ : IsSeamShift (B.hom₂ κ) s)
    (hκ' : IsSeamShift (B.hom₂ κ') t) :
    IsSeamShift (B.hom₂ (tensorMap₂ B.toSymMonBicat.monoidal.tensor κ κ'))
      (pushComponents (continuous_sumInl f g) s + pushComponents (continuous_sumInr f g) t) := by
  obtain ⟨e, k, ρ, hk, he0, hecl, hρ⟩ := hκ
  obtain ⟨e', k', ρ', hk', he0', hecl', hρ'⟩ := hκ'
  obtain ⟨x, y, z, hx, hy, hz, j₁', j₂', i₁', i₂', hu'⟩ := B.isTensorUnion.2 κ κ'
  obtain ⟨x₀, y₀, z₀, hx₀, hy₀, hz₀, j₁, j₂, i₁, i₂, hu⟩ := B.isTensorUnion.2 (𝟙 f) (𝟙 g)
  obtain ⟨σ₁, hσ₁⟩ := (isRelated_of_mk_eq_mk
    (hx₀.trans (mk_eq_hom₂_id hdet f he0 hecl).symm)).exists_shiftsBy
  obtain ⟨σ₂, hσ₂⟩ := (isRelated_of_mk_eq_mk (hk.trans hx.symm)).exists_shiftsBy
  obtain ⟨τ₁, hτ₁⟩ := (isRelated_of_mk_eq_mk
    (hy₀.trans (mk_eq_hom₂_id hdet g he0' hecl').symm)).exists_shiftsBy
  obtain ⟨τ₂, hτ₂⟩ := (isRelated_of_mk_eq_mk (hk'.trans hy.symm)).exists_shiftsBy
  obtain ⟨Φ, r, hΦ, hr⟩ := exists_shiftsBy_union hu hu' ((hσ₁.trans hρ).trans hσ₂)
    ((hτ₁.trans hρ').trans hτ₂)
  obtain ⟨e'', he'', he0'', hecl''⟩ :=
    exists_id_rep (B.toSymMonBicat.monoidal.tensorHom f g)
  obtain ⟨θ, hθ⟩ := (isRelated_of_mk_eq_mk (show TwoClass.mk e'' = TwoClass.mk z₀ by
    rw [he'', hz₀]; exact congrArg B.hom₂ (tensorMap₂_id _ _ _).symm)).exists_shiftsBy
  refine ⟨e'', z, _, hz, he0'', hecl'', (hθ.trans hΦ).congr fun U hU => ?_⟩
  obtain ⟨V, hV, hUV⟩ := exists_part_of_trace hθ.1 U hU
  obtain ⟨⟨m₁, m₂, hm, hs, hs'⟩, -⟩ := id hu
  have hT := isClopen_trace e'' hU
  have hpre : θ.symm ⁻¹' boundingTrace e'' U = boundingTrace z₀ V := by
    ext q
    rw [mem_preimage, hUV, θ.apply_symm_apply]
  simp only [zero_add, componentSum_add, componentSum_pushComponents _ hT,
    componentSum_pushComponents _ (hT.preimage (continuous_sourcePoint e'')), hpre, hr V hV,
    pushComponents_zero, add_zero]
  have hs0 : ∀ p, θ (sourcePoint e'' p) = sourcePoint z₀ p := hθ.1.apply_endPoints.1
  have hj₁ : Continuous j₁ := hu.2.2.1.2.2.1.1.contMDiff.continuous
  have hj₂ : Continuous j₂ := hu.2.2.1.2.2.2.1.contMDiff.continuous
  rw [componentSum_pushComponents _ ((isClopen_trace z₀ hV).preimage hj₁),
    componentSum_pushComponents _ (((isClopen_trace z₀ hV).preimage hj₁).preimage
      σ₁.symm.continuous),
    componentSum_pushComponents _ ((isClopen_trace z₀ hV).preimage hj₂),
    componentSum_pushComponents _ (((isClopen_trace z₀ hV).preimage hj₂).preimage
      τ₁.symm.continuous)]
  congr 1 <;> refine congrArg (componentSum _) (Set.ext fun p => ?_)
  · simp only [mem_preimage, hUV, hs0]
    rw [← hσ₁.1.apply_endPoints.1 p, σ₁.symm_apply_apply]
    exact iff_of_eq (congrArg (· ∈ boundingTrace z₀ V) ((congrArg (sourcePoint z₀)
      ((eq_of_homUnion hm (B.isTensorUnion.1 f g)).1 p).symm).trans (hs _ p)))
  · simp only [mem_preimage, hUV, hs0]
    rw [← hτ₁.1.apply_endPoints.1 p, τ₁.symm_apply_apply]
    exact iff_of_eq (congrArg (· ∈ boundingTrace z₀ V) ((congrArg (sourcePoint z₀)
      ((eq_of_homUnion hm (B.isTensorUnion.1 f g)).2 p).symm).trans (hs' _ p)))

/-- The points of the incoming end of the surface of a tensor product are those of the two
factors. -/
theorem exists_tensor_inPoint (a a' : B.toSymMonBicat.carrier) :
    ∃ (ι₁ : (B.obj a).manifold.carrier →
        (B.obj (B.toSymMonBicat.monoidal.tensorObj a a')).manifold.carrier)
      (ι₂ : (B.obj a').manifold.carrier →
        (B.obj (B.toSymMonBicat.monoidal.tensorObj a a')).manifold.carrier),
      Continuous ι₁ ∧ Continuous ι₂ ∧ range ι₁ ∪ range ι₂ = univ ∧
        ∀ {b b' : B.toSymMonBicat.carrier} (f : a ⟶ b) (g : a' ⟶ b'),
          (∀ p, inPoint (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)) (ι₁ p) =
            B.cells.sumInl f g (inPoint (B.hom f) p)) ∧
          ∀ q, inPoint (B.hom (B.toSymMonBicat.monoidal.tensorHom f g)) (ι₂ q) =
            B.cells.sumInr f g (inPoint (B.hom g) q) := by
  obtain ⟨-, ι₁, ι₂, hι₁, hι₂, h₁, h₂⟩ := B.obj_tensor a a'
  have key : ∀ {M N C : ClosedOrientedManifold 1}, C = M.sum N →
      ∀ {i : M.carrier → C.carrier} {j : N.carrier → C.carrier},
        HEq i (Sum.inl : M.carrier → M.carrier ⊕ N.carrier) →
        HEq j (Sum.inr : N.carrier → M.carrier ⊕ N.carrier) →
        Continuous i ∧ Continuous j ∧ range i ∪ range j = univ := by
    rintro M N C rfl i j hi hj
    obtain rfl := eq_of_heq hi
    obtain rfl := eq_of_heq hj
    exact ⟨continuous_inl, continuous_inr, range_inl_union_range_inr⟩
  obtain ⟨c₁, c₂, hc⟩ := key (B.cells.obj_tensor a a') hι₁ hι₂
  refine ⟨ι₁, ι₂, c₁, c₂, hc, fun f g => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, ⟨hi₁, hi₂⟩, -⟩ := B.isTensorUnion.1 f g
  exact ⟨fun p => hi₁ _ p _ (h₁ _ p), fun q => hi₂ _ q _ (h₂ _ q)⟩

variable {P : SymmetricMonoidalPresentation.{u}} {ψ : P.Model B.toSymMonBicat}
  {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N} {π : ModelComparison φ ψ}
  {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))}
  (hdet : ∀ A A', WeightsDetermine A A') (hloc : ∀ A A', GluingLocality A A')
  (hhloc : ∀ A A' A'', HorizontalGluingLocality A A' A'') (hall : ∀ A A', HasAllShifts A A')
  (hφ : IsParagraphFull φ)
  (hobj : ∀ (x : P.gen₀) (u : ConnectedComponents (B.obj (ψ.obj x)).manifold.carrier →₀ ℤ),
    ∃ l ∈ L x, IsSeamShift
      (B.hom₂ (π.map (f := .word (.sym (.id (.of x)))) (g := .word (.sym (.id (.of x)))) l))
      (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.obj x)))) u))
include hdet hloc hall hφ hobj

/-- Every function of the circles of a word is the shift of one of its loops. -/
theorem exists_wordShift : ∀ (b : FreeMonoidalCategory P.gen₀)
    (u : ConnectedComponents (B.obj (ψ.word b)).manifold.carrier →₀ ℤ),
    ∃ z ∈ wordShifts φ L b,
      IsSeamShift (B.hom₂ (π.map (f := .word (.sym (.id b))) (g := .word (.sym (.id b))) z))
        (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.word b)))) u)
  | .of x, u => hobj x u
  | .unit, u => by
    have : IsEmpty (B.obj (ψ.word .unit)).manifold.carrier := by
      show IsEmpty (B.obj B.toSymMonBicat.monoidal.tensorUnit.unit).manifold.carrier
      rw [B.cells.obj_unit]
      infer_instance
    refine ⟨𝟙 _, mem_singleton _, ?_⟩
    obtain rfl : u = 0 := Finsupp.ext fun c => by
      obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
      exact isEmptyElim x
    refine (congrArg (fun κ => IsSeamShift (B.hom₂ κ) _)
      (π.map_id (.word (.sym (.id .unit))))).mpr ?_
    have h0 := isSeamShift_id (B := B) (𝟙 (ψ.word .unit))
    rw [← pushComponents_zero (continuous_inPoint (B.hom (𝟙 (ψ.word .unit))))] at h0
    exact h0
  | .tensor a a', u => by
    obtain ⟨ι₁, ι₂, hc₁, hc₂, hcov, hin⟩ := exists_tensor_inPoint (B := B) (ψ.word a) (ψ.word a')
    obtain ⟨v, w, rfl⟩ := exists_mapDomain_add_eq hc₁ hc₂ hcov u
    obtain ⟨x, hx, hxv⟩ := exists_wordShift a v
    obtain ⟨y, hy, hyw⟩ := exists_wordShift a' w
    refine ⟨_, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [π.map_pairLoop hφ x y]
    obtain ⟨Θ, hΘ, -⟩ := B.cells.tensorId (ψ.word a) (ψ.word a')
    obtain ⟨Ψ, _, ⟨δ, hδ, hΨin⟩, _, hΨ, -⟩ := id hΘ
    have hΘc : Continuous Θ := by
      rw [← show (⇑Ψ : _ → _) = Θ from funext hΨ]
      exact Ψ.continuous
    have hcj := (hxv.tensor hdet hyw).conj hdet hloc hall
      (B.toSymMonBicat.monoidal.tensorIdIso (ψ.word a) (ψ.word a')) hΘ hΘc
    have h0 : (Manifold.halfLineMk 0).1 0 < δ :=
      ((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt hδ
    have hstart : ∀ c, Θ (inPoint (B.hom (B.toSymMonBicat.monoidal.tensorHom
        (𝟙 (ψ.word a)) (𝟙 (ψ.word a')))) c) = inPoint (B.hom (𝟙 _)) c := fun c =>
      (hΨ _).symm.trans (hΨin (_, c) h0)
    have he : ∀ p, Θ (B.cells.sumInl (𝟙 (ψ.word a)) (𝟙 (ψ.word a'))
        (inPoint (B.hom (𝟙 (ψ.word a))) p)) = inPoint (B.hom (𝟙 _)) (ι₁ p) := fun p =>
      (congrArg Θ ((hin _ _).1 p)).symm.trans (hstart _)
    have he' : ∀ q, Θ (B.cells.sumInr (𝟙 (ψ.word a)) (𝟙 (ψ.word a'))
        (inPoint (B.hom (𝟙 (ψ.word a'))) q)) = inPoint (B.hom (𝟙 _)) (ι₂ q) := fun q =>
      (congrArg Θ ((hin _ _).2 q)).symm.trans (hstart _)
    have key : pushComponents hΘc
        (pushComponents (continuous_sumInl (𝟙 (ψ.word a)) (𝟙 (ψ.word a')))
            (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.word a)))) v) +
          pushComponents (continuous_sumInr (𝟙 (ψ.word a)) (𝟙 (ψ.word a')))
            (pushComponents (continuous_inPoint (B.hom (𝟙 (ψ.word a')))) w)) =
        pushComponents (continuous_inPoint (B.hom (𝟙
          (B.toSymMonBicat.monoidal.tensorObj (ψ.word a) (ψ.word a')))))
            (pushComponents hc₁ v + pushComponents hc₂ w) := by
      rw [pushComponents_add, pushComponents_add, pushComponents_comp, pushComponents_comp,
        pushComponents_comp, pushComponents_comp, pushComponents_comp, pushComponents_comp]
      exact congrArg₂ (· + ·)
        (pushComponents_congr _ _ (fun p => (congrArg connectedComponent (he p)) ▸
          mem_connectedComponent) v)
        (pushComponents_congr _ _ (fun q => (congrArg connectedComponent (he' q)) ▸
          mem_connectedComponent) w)
    exact (congrArg (IsSeamShift _) key).mp hcj

include hhloc

/-- **The loops realise the functions of the circles.** -/
theorem realisesLoops_of_objects : RealisesLoops π L := fun b u => by
  obtain ⟨z, hz, hzu⟩ := exists_wordShift hdet hloc hall hφ hobj b u
  refine ⟨z, hz, fun a g => ?_, fun c f => ?_⟩
  · rw [π.map_outLoop hφ g z]
    exact isSeamShift_outLoop hdet hloc hall hhloc (ψ.sentence g) hzu
  · rw [π.map_inLoop hφ f z]
    exact isSeamShift_inLoop hdet hloc hall hhloc (ψ.sentence f) hzu

/-- **The shifts realise the functions of the components**, where every component of a
generating surface meets an end. -/
theorem realisesShifts_of_objects
    (hsurf : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄ (e : P.gen₁ a b)
      (p : (B.hom (ψ.sentence (.word (.gen e)))).bordism.carrier),
      (∃ q, p ∈ connectedComponent (inPoint (B.hom (ψ.sentence (.word (.gen e)))) q)) ∨
        ∃ q, p ∈ connectedComponent (outPoint (B.hom (ψ.sentence (.word (.gen e)))) q)) :
    RealisesShifts π L := by
  intro a b f
  induction f with
  | @word a b w =>
    intro u
    have hreach : ∀ p : (B.hom (ψ.sentence (.word w))).bordism.carrier,
        (∃ q, p ∈ connectedComponent (inPoint (B.hom (ψ.sentence (.word w))) q)) ∨
          ∃ q, p ∈ connectedComponent (outPoint (B.hom (ψ.sentence (.word w))) q) := by
      cases w with
      | gen e => exact hsurf e
      | sym s =>
        refine fun p => Or.inl ?_
        cases s with
        | id a =>
          obtain ⟨c, hc⟩ := B.cells.hom_id (ψ.word a)
          exact exists_mem_connectedComponent_inCollar ⟨id, c, HEq.rfl, hc⟩ p
        | assoc a b c => exact exists_mem_connectedComponent_inCollar (B.cells.hom_assoc _ _ _).1 p
        | leftUnitor a =>
          exact exists_mem_connectedComponent_inCollar (B.cells.hom_leftUnitor _).1 p
        | rightUnitor a =>
          exact exists_mem_connectedComponent_inCollar (B.cells.hom_rightUnitor _).2 p
        | braid a b => exact exists_mem_connectedComponent_inCollar (B.cells.hom_braiding _ _).1 p
      | symInv s =>
        refine fun p => Or.inl ?_
        cases s with
        | id a =>
          obtain ⟨c, hc⟩ := B.cells.hom_id (ψ.word a)
          exact exists_mem_connectedComponent_inCollar ⟨id, c, HEq.rfl, hc⟩ p
        | assoc a b c => exact exists_mem_connectedComponent_inCollar (B.cells.hom_assoc _ _ _).2 p
        | leftUnitor a =>
          exact exists_mem_connectedComponent_inCollar (B.cells.hom_leftUnitor _).2 p
        | rightUnitor a =>
          exact exists_mem_connectedComponent_inCollar (B.cells.hom_rightUnitor _).1 p
        | braid a b => exact exists_mem_connectedComponent_inCollar (B.cells.hom_braiding _ _).2 p
    obtain ⟨s, t, rfl⟩ := exists_pushComponents_add_eq (continuous_inPoint _)
      (continuous_outPoint _) hreach u
    obtain ⟨x, hx, hxs⟩ := exists_wordShift hdet hloc hall hφ hobj _ s
    obtain ⟨y, hy, hyt⟩ := exists_wordShift hdet hloc hall hφ hobj _ t
    refine ⟨_, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    have hin := π.map_inLoop hφ (.word w) x
    have hout := π.map_outLoop hφ (.word w) y
    have hmap := π.map_comp hφ (f := .word w) (g := .word w) (h := .word w)
      (inLoop x (φ.sentence (.word w))) (outLoop (φ.sentence (.word w)) y)
    rw [hin, hout] at hmap
    refine (congrArg (fun κ => IsSeamShift (B.hom₂ κ) _) hmap).mpr ?_
    exact (isSeamShift_inLoop hdet hloc hall hhloc _ hxs).comp hdet hloc hall
      (isSeamShift_outLoop hdet hloc hall hhloc _ hyt)
  | comp f g ihf ihg =>
    intro u
    obtain ⟨s, t, rfl⟩ := exists_mapDomain_add_eq
      (continuous_cells_inl (B := B) (ψ.sentence g) (ψ.sentence f))
      (continuous_cells_inr (ψ.sentence g) (ψ.sentence f))
      (B.cells.isGluing (ψ.sentence g) (ψ.sentence f)).2.2.1.1 u
    obtain ⟨x, hx, hxs⟩ := ihg s
    obtain ⟨y, hy, hyt⟩ := ihf t
    refine ⟨_, ⟨y, hy, x, hx, rfl⟩, ?_⟩
    rw [π.map_hcomp hφ y x]
    exact hxs.hcomp hdet hhloc hyt
  | tensor f g ihf ihg =>
    intro u
    obtain ⟨s, t, rfl⟩ := exists_mapDomain_add_eq
      (continuous_sumInl (B := B) (ψ.sentence f) (ψ.sentence g))
      (continuous_sumInr (ψ.sentence f) (ψ.sentence g))
      (B.isTensorUnion.1 (ψ.sentence f) (ψ.sentence g)).2.1.2.1.sup_eq_top u
    obtain ⟨x, hx, hxs⟩ := ihf s
    obtain ⟨y, hy, hyt⟩ := ihg t
    refine ⟨_, ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [π.map_tensor hφ x y]
    exact hxs.tensor hdet hyt

end BordismPresentation.Signature

end
