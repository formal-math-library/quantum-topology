import Canon.Bridge.Proofs.Virtual.Irreducible

/-!
# Irreducible representatives of oriented links in thickened surfaces

Oriented links are compared by diffeomorphisms of the thickened surfaces which carry each
component, with its parameter, onto a component.  Stable equivalence of oriented links descends to
irreducible pairs and passes along turns of clopen parts of the surface, so that uniqueness of the
irreducible pair, known for diffeomorphisms of product form, holds with all orientation-preserving
diffeomorphisms of pairs among the moves.

## Main results

* `Export.SurfacePair.exists_orientedDescent`: descent to an irreducible oriented pair.
* `Export.SurfacePair.exists_diffeomorph_of_eqvGen`: uniqueness of the irreducible oriented pair.
-/

open scoped Manifold ContDiff
open Virtual

noncomputable section

namespace Export.SurfacePair

variable {P Q R : SurfaceLink}

/-- An orientation-preserving diffeomorphism of the thickened surfaces carries the components of
the first link, parameters included, onto those of the second. -/
def Matches (P Q : SurfaceLink) : Prop :=
  ∃ (Φ : (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), Q.model.prod (𝓡∂ 1)⟯ (Q.S × unitInterval))
    (σ : Fin P.n ≃ Fin Q.n),
    P.thickenedOrientation.Preserves Q.thickenedOrientation Φ ∧
      ∀ i t, Φ (P.link i t) = Q.link (σ i) t

/-- Matching pairs compose. -/
theorem Matches.trans (h : Matches P Q) (h' : Matches Q R) : Matches P R := by
  obtain ⟨Φ, σ, hΦ, hl⟩ := h
  obtain ⟨Φ', σ', hΦ', hl'⟩ := h'
  refine ⟨Φ.trans Φ', σ.trans σ', hΦ.diffeomorph_trans hΦ', fun i t => ?_⟩
  rw [Diffeomorph.coe_trans, Function.comp_apply, hl, hl']
  rfl

/-- Matching is symmetric. -/
theorem Matches.symm (h : Matches P Q) : Matches Q P := by
  obtain ⟨Φ, σ, hΦ, hl⟩ := h
  refine ⟨Φ.symm, σ.symm, hΦ.diffeomorph_symm, fun i t => ?_⟩
  rw [← Φ.symm_apply_apply (P.link (σ.symm i) t), hl, σ.apply_symm_apply]

/-- Isotopic oriented links match. -/
theorem matches_of_isIsotopic (h : P.IsIsotopic Q) : Matches P Q := by
  obtain ⟨L, h₁, h₂, ⟨σ, he⟩, rfl⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ :=
    Knot.Link.exists_ambient_isotopy_of_isotopicB (L := P.link.reindex σ)
      (fun i t => P.mem_interior (σ i) t) h₁ he
  refine ⟨ψ 1, σ.symm, SurfaceLink.preserves_of_isotopy P ψ hψ hψ0 1, fun i t => ?_⟩
  have h := hψ1 (σ.symm i) t
  rwa [show (P.link.reindex σ) (σ.symm i) = P.link i from
    congrArg P.link.toFun (σ.apply_symm_apply i)] at h

/-- Pairs which differ by a diffeomorphism of product form match. -/
theorem matches_of_isProductIsomorphic (h : P.IsProductIsomorphic Q) : Matches P Q := by
  obtain ⟨f, hn, hf, hlink⟩ := h
  exact ⟨f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞), finCongr hn,
    hf.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _) (f.mdifferentiable (by simp))
      mdifferentiable_id, fun i t => (hlink i t).symm⟩

/-- Stably equivalent irreducible oriented links differ by an isotopy and a diffeomorphism of
product form. -/
theorem exists_isIsotopic_isProductIsomorphic (hP : P.IsIrreducible) (hQ : Q.IsIrreducible)
    (h : P.OrientedStablyEquivalent Q) :
    ∃ P', P.IsIsotopic P' ∧ P'.IsProductIsomorphic Q := by
  obtain ⟨L, hL⟩ := P.exists_isModelledBy
  obtain ⟨L', hL'⟩ := Q.exists_isModelledBy
  exact hL.exists_isIsotopic_isProductIsomorphic hL'
    (Canon.kuperberg_irreducible_representative_proved.2.2 L L' (hP.isIrreducible_model hL)
      (hQ.isIrreducible_model hL')
      ((SurfaceLink.orientedStablyEquivalent_iff_isStablyEquivalent hL hL').1 h))

/-- Stably equivalent irreducible oriented links match. -/
theorem matches_of_orientedStablyEquivalent (hP : P.IsIrreducible) (hQ : Q.IsIrreducible)
    (h : P.OrientedStablyEquivalent Q) : Matches P Q :=
  let ⟨_, h₁, h₂⟩ := exists_isIsotopic_isProductIsomorphic hP hQ h
  (matches_of_isIsotopic h₁).trans (matches_of_isProductIsomorphic h₂)

/-- Every oriented link comes down to an irreducible one by isotopies and vertical
destabilisations. -/
theorem exists_orientedDescent (P : SurfaceLink) : ∃ Q, Q.IsIrreducible ∧
    Relation.ReflTransGen (fun A B => A.IsIsotopic B ∨ A.IsVerticalDestabilisation B) P Q := by
  obtain ⟨L, hL⟩ := P.exists_isModelledBy
  induction hn : L.descent using Nat.strong_induction_on generalizing P L with
  | _ n ih =>
  by_cases hirr : P.IsIrreducible
  · exact ⟨P, hirr, .refl⟩
  · obtain ⟨R, hR⟩ := not_not.1 hirr
    obtain ⟨P', R', hPP', hR', -⟩ := hR.exists_isVerticalDestabilisation_reorient
    obtain ⟨L₁, hL₁⟩ := P'.exists_isModelledBy
    obtain ⟨L₂, hL₂⟩ := R'.exists_isModelledBy
    obtain ⟨Q, hQ, hQs⟩ := ih _
      (hn ▸ (hPP'.isIsomorphic_models hL hL₁).descent_eq ▸
        (hR'.isDestabilisation_models hL₁ hL₂).descent_lt) R' L₂ hL₂ rfl
    exact ⟨Q, hQ, .head (.inl hPP') (.head (.inr hR') hQs)⟩

/-- A descent is a stable equivalence of oriented links. -/
theorem orientedStablyEquivalent_of_descent
    (h : Relation.ReflTransGen (fun A B => A.IsIsotopic B ∨ A.IsVerticalDestabilisation B) P Q) :
    P.OrientedStablyEquivalent Q := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih =>
    refine .trans _ _ _ ih (.rel _ _ ?_)
    exact hs.imp_right Or.inr

/-- A turn of a clopen part passes along an isotopy. -/
theorem exists_flipOn_of_isIsotopic (h : P.IsIsotopic Q) {U : Set P.S} (hU : IsClopen U) :
    ∃ (U' : Set Q.S) (hU' : IsClopen U'), (P.flipOn hU).IsIsotopic (Q.flipOn hU') := by
  obtain ⟨L, h₁, h₂, ⟨σ, F, hF, hF0, hF1⟩, rfl⟩ := h
  refine ⟨U, hU, L.mapDiffeo (P.flipDiffeo hU), fun i t => P.flipMap_mem_interior U (h₁ i t),
    ((P.withLink L h₁ h₂).flipOn (U := U) hU).meets,
    ⟨σ, fun u => (F u).mapDiffeo (P.flipDiffeo hU), fun i => ?_, ?_, ?_⟩, rfl⟩
  · exact (P.contMDiff_flipMap hU).comp (hF i)
  · simp only [hF0]
    rfl
  · simp only [hF1]
    rfl

/-- A turn of a clopen part passes along a vertical destabilisation. -/
theorem exists_flipOn_of_isVerticalDestabilisation (h : P.IsVerticalDestabilisation Q)
    {U : Set P.S} (hU : IsClopen U) :
    ∃ (U' : Set Q.S) (hU' : IsClopen U'),
      (P.flipOn hU).IsVerticalDestabilisation (Q.flipOn hU') := by
  obtain ⟨c, g, hn, ⟨hsrc, hdiscs, hor⟩, hmiss, hlink⟩ := h
  have himg : ∀ V : Set P.S, IsClopen V → Disjoint V c.carrier →
      IsClopen (g '' V) := fun V hV hVc => by
    have hsub : V ⊆ g.source := hsrc ▸ Set.subset_compl_iff_disjoint_right.2 hVc
    exact ⟨(hV.1.isCompact.image_of_continuousOn (g.contMDiffOn.continuousOn.mono hsub)).isClosed,
      g.toOpenPartialHomeomorph.isOpen_image_of_subset_source hV.2 hsub⟩
  have hconn : IsPreconnected c.carrier := by
    rw [show c.carrier = Set.range (c 0) by
      ext; simp [Knot.Link.mem_carrier]]
    exact isPreconnected_range (c.contMDiff 0).continuous
  obtain ⟨U', hU', hiff⟩ : ∃ U' : Set Q.S, IsClopen U' ∧ ∀ x ∈ g.source, g x ∈ U' ↔ x ∈ U := by
    by_cases hc : (c.carrier ∩ U).Nonempty
    · have hcU : Disjoint Uᶜ c.carrier :=
        Set.disjoint_compl_left_iff_subset.2 (hconn.subset_isClopen hU hc)
      have hsub : Uᶜ ⊆ g.source := hsrc ▸ Set.subset_compl_iff_disjoint_right.2 hcU
      refine ⟨(g '' Uᶜ)ᶜ, (himg _ hU.compl hcU).compl, fun x hx => ?_⟩
      exact ⟨fun h' => by_contra fun h'' => h' ⟨x, h'', rfl⟩,
        fun h' ⟨z, hz, hzx⟩ => hz (g.toPartialEquiv.injOn (hsub hz) hx hzx ▸ h')⟩
    · have hcU : Disjoint U c.carrier := Set.disjoint_right.2 fun x hx hxU => hc ⟨x, hx, hxU⟩
      have hsub : U ⊆ g.source := hsrc ▸ Set.subset_compl_iff_disjoint_right.2 hcU
      exact ⟨g '' U, himg _ hU hcU, fun x hx =>
        ⟨fun ⟨z, hz, hzx⟩ => g.toPartialEquiv.injOn (hsub hz) hx hzx ▸ hz,
          fun h' => ⟨x, h', rfl⟩⟩⟩
  refine ⟨U', hU', c, g, hn, ⟨hsrc, hdiscs, fun x hx => (hor x hx).negOn hU hU' (hiff x hx)⟩,
    fun i t => ?_, fun i t => ?_⟩
  · show (P.flipMap U (P.link i t)).1 ∉ c.carrier
    rw [P.fst_flipMap]
    exact hmiss i t
  · show Q.flipMap U' (Q.link (Fin.cast hn (id i : Fin P.n)) t) =
      (g (P.flipMap U (P.link i t)).1, (P.flipMap U (P.link i t)).2)
    revert i
    show ∀ i : Fin P.n, _
    intro i
    rw [id, hlink]
    have hx : (P.link i t).1 ∈ g.source := hsrc ▸ hmiss i t
    by_cases hxU : (P.link i t).1 ∈ U
    · rw [P.flipMap_of_mem hxU, Q.flipMap_of_mem (p := (g (P.link i t).1, (P.link i t).2))
        ((hiff _ hx).2 hxU)]
    · rw [P.flipMap_of_notMem hxU, Q.flipMap_of_notMem (p := (g (P.link i t).1, (P.link i t).2))
        (fun h' => hxU ((hiff _ hx).1 h'))]

/-- A descent of oriented links can be turned upside down on a clopen part of the surface. -/
theorem exists_flipOn_descent
    (h : Relation.ReflTransGen (fun A B => A.IsIsotopic B ∨ A.IsVerticalDestabilisation B) P Q)
    {U : Set P.S} (hU : IsClopen U) :
    ∃ (U' : Set Q.S) (hU' : IsClopen U'),
      Relation.ReflTransGen (fun A B => A.IsIsotopic B ∨ A.IsVerticalDestabilisation B)
        (P.flipOn hU) (Q.flipOn hU') := by
  induction h with
  | refl => exact ⟨U, hU, .refl⟩
  | tail _ hs ih =>
    obtain ⟨V, hV, hPV⟩ := ih
    rcases hs with hs | hs
    · obtain ⟨V', hV', h'⟩ := exists_flipOn_of_isIsotopic hs hV
      exact ⟨V', hV', hPV.tail (.inl h')⟩
    · obtain ⟨V', hV', h'⟩ := exists_flipOn_of_isVerticalDestabilisation hs hV
      exact ⟨V', hV', hPV.tail (.inr h')⟩

/-- A turned pair matches the pair itself. -/
theorem matches_flipOn (P : SurfaceLink) {U : Set P.S} (hU : IsClopen U) :
    Matches P (P.flipOn hU) :=
  ⟨P.flipDiffeo hU, Equiv.refl _, P.preserves_flipDiffeo hU, fun _ _ => rfl⟩

/-- A matching which keeps the lower boundary surface below is a diffeomorphism of product form
followed by an isotopy. -/
theorem orientedStablyEquivalent_of_lower {A : SurfaceLink}
    (Ψ : (A.S × unitInterval) ≃ₘ⟮A.model.prod (𝓡∂ 1), Q.model.prod (𝓡∂ 1)⟯ (Q.S × unitInterval))
    (hΨ : A.thickenedOrientation.Preserves Q.thickenedOrientation Ψ)
    (hbot : ∀ p, (Ψ p).2 = 0 ↔ p.2 = 0) (σ : Fin A.n ≃ Fin Q.n)
    (hΨl : ∀ i t, Ψ (A.link i t) = Q.link (σ i) t) : A.OrientedStablyEquivalent Q := by
  obtain ⟨f, hf, hiso⟩ :=
    Knot.Link.exists_diffeomorph_isotopicB_mapDiffeo Ψ hΨ hbot A.link A.mem_interior
  let F := f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)
  -- the pair is any one on the thickened surface of `Q`
  suffices h : ∀ {m : ℕ} (K : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) m)
      (hK₁ : ∀ i t, 0 < ((K i t).2 : ℝ) ∧ ((K i t).2 : ℝ) < 1)
      (hK₂ : ∀ x, ∃ i t, K i t ∈ connectedComponent x) (σ : Fin A.n ≃ Fin m),
      (∀ i t, Ψ (A.link i t) = K (σ i) t) → A.OrientedStablyEquivalent
        { Q with n := m, link := K, mem_interior := hK₁, meets := hK₂ } from
    h Q.link Q.mem_interior Q.meets σ hΨl
  intro m K hK₁ hK₂ σ hK
  obtain rfl : A.n = m := Fin.equiv_iff_eq.1 ⟨σ⟩
  let K' := A.link.mapDiffeo F
  have h₂ : ∀ x : Q.S × unitInterval, ∃ i t, K' i t ∈ connectedComponent x := fun x => by
    obtain ⟨i, t, hit⟩ := A.meets (F.symm x)
    exact ⟨i, t, (isPreconnected_connectedComponent.image F F.continuous.continuousOn
      ).subset_connectedComponent ⟨F.symm x, mem_connectedComponent, F.apply_symm_apply x⟩
        ⟨_, hit, rfl⟩⟩
  let Q' : SurfaceLink := { Q with
    n := A.n, link := K', mem_interior := fun i t => A.mem_interior i t, meets := h₂ }
  have h1 : A.IsProductIsomorphic Q' := ⟨f, rfl, hf, fun _ _ => rfl⟩
  have h2 : Q'.IsIsotopic
      { Q with n := A.n, link := K, mem_interior := hK₁, meets := hK₂ } := by
    refine ⟨K, hK₁, hK₂, ⟨σ.symm, ?_⟩, rfl⟩
    have e : (A.link.mapDiffeo Ψ).reindex σ.symm = K := Knot.Link.ext fun i t =>
      (hK (σ.symm i) t).trans (congrArg (fun j => K j t) (σ.apply_symm_apply i))
    exact e ▸ hiso.symm.reindex σ.symm
  exact .trans _ _ _ (.rel _ _ (.inr (.inl h1))) (.rel _ _ (.inl h2))


/-- A matching becomes a stable equivalence of oriented links after a turn of a clopen part. -/
theorem Matches.exists_flipOn (h : Matches P Q) :
    ∃ (U : Set P.S) (hU : IsClopen U), (P.flipOn hU).OrientedStablyEquivalent Q := by
  obtain ⟨Φ, σ, hΦ, hl⟩ := h
  set U : Set P.S := {x | (Φ (x, 0)).2 = 1}
  have hU : IsClopen U := SurfaceLink.isClopen_setOf_snd_eq_one Φ (Or.inl rfl)
  let Ψ := (P.flipDiffeo hU).symm.trans Φ
  -- the turned diffeomorphism keeps the lower boundary surface below
  have key : ∀ (x : P.S) (s : unitInterval), s = 0 ∨ s = 1 →
      ((Ψ (x, s)).2 = 0 ↔ s = 0) := fun x s hs => by
    show (Φ (P.flipMap U (x, s))).2 = 0 ↔ s = 0
    have h0 := (SurfaceLink.snd_diffeomorph_mem_iff Φ (x, 0)).2 (Or.inl rfl)
    have h1 := (SurfaceLink.snd_diffeomorph_mem_iff Φ (x, 1)).2 (Or.inr rfl)
    have hne := SurfaceLink.snd_apply_zero_ne_snd_apply_one Φ x
    by_cases hx : x ∈ U
    · have hx' : (Φ (x, 0)).2 = 1 := hx
      have h10 : (Φ (x, 1)).2 = 0 := h1.resolve_right fun h' => hne (hx'.trans h'.symm)
      rw [P.flipMap_of_mem (p := (x, s)) hx]
      rcases hs with rfl | rfl <;> simp [hx', h10]
    · have h00 : (Φ (x, 0)).2 = 0 := h0.resolve_right hx
      rw [P.flipMap_of_notMem (p := (x, s)) hx]
      rcases hs with rfl | rfl
      · simp [h00]
      · simpa using fun h' : (Φ (x, 1)).2 = 0 => hne (h00.trans h'.symm)
  have hbot : ∀ p, (Ψ p).2 = 0 ↔ p.2 = 0 := fun p => by
    refine ⟨fun h' => ?_, fun h' => (key p.1 p.2 (Or.inl h')).2 h'⟩
    exact (key p.1 p.2 ((SurfaceLink.snd_diffeomorph_mem_iff Ψ p).1 (Or.inl h'))).1 h'
  have hΨ : (P.flipOn hU).thickenedOrientation.Preserves Q.thickenedOrientation Ψ :=
    (P.preserves_flipDiffeo hU).diffeomorph_symm.diffeomorph_trans hΦ
  have hΨl : ∀ i t, Ψ ((P.flipOn hU).link i t) = Q.link (σ i) t := fun i t =>
    (congrArg Φ (P.flipMap_flipMap U (P.link i t))).trans (hl i t)
  refine ⟨U, hU, ?_⟩
  exact orientedStablyEquivalent_of_lower (A := P.flipOn hU) Ψ hΨ hbot σ hΨl

/-- Irreducible oriented links related by stable equivalence and by all orientation-preserving
diffeomorphisms of pairs differ by one such diffeomorphism. -/
theorem exists_diffeomorph_of_eqvGen (hP : P.IsIrreducible) (hQ : Q.IsIrreducible)
    (h : Relation.EqvGen (fun A B : SurfaceLink => A.OrientedStablyEquivalent B ∨ Matches A B)
      P Q) : Matches P Q := by
  suffices key : ∀ A₀ B₀, A₀.IsIrreducible → B₀.IsIrreducible →
      Relation.ReflTransGen (fun A B => A.IsIsotopic B ∨ A.IsVerticalDestabilisation B) P A₀ →
      Relation.ReflTransGen (fun A B => A.IsIsotopic B ∨ A.IsVerticalDestabilisation B) Q B₀ →
      Matches A₀ B₀ from key P Q hP hQ .refl .refl
  clear hP hQ
  induction h with
  | rel A B hs =>
    intro A₀ B₀ hA hB hA₀ hB₀
    rcases hs with hs | hs
    · exact matches_of_orientedStablyEquivalent hA hB
        (.trans _ _ _ (.symm _ _ (orientedStablyEquivalent_of_descent hA₀))
          (.trans _ _ _ hs (orientedStablyEquivalent_of_descent hB₀)))
    · obtain ⟨U, hU, hi⟩ := hs.exists_flipOn
      obtain ⟨U', hU', hd⟩ := exists_flipOn_descent hA₀ hU
      exact (matches_flipOn A₀ hU').trans (matches_of_orientedStablyEquivalent (hA.flipOn hU') hB
        (.trans _ _ _ (.symm _ _ (orientedStablyEquivalent_of_descent hd))
          (.trans _ _ _ hi (orientedStablyEquivalent_of_descent hB₀))))
  | refl A =>
    intro A₀ B₀ hA hB hA₀ hB₀
    exact matches_of_orientedStablyEquivalent hA hB
      (.trans _ _ _ (.symm _ _ (orientedStablyEquivalent_of_descent hA₀))
        (orientedStablyEquivalent_of_descent hB₀))
  | symm A B _ ih => exact fun A₀ B₀ hA hB hA₀ hB₀ => (ih B₀ A₀ hB hA hB₀ hA₀).symm
  | trans A B C _ _ ih ih' =>
    intro A₀ C₀ hA hC hA₀ hC₀
    obtain ⟨B₀, hB₀, hB⟩ := exists_orientedDescent B
    exact (ih A₀ B₀ hA hB₀ hA₀ hB).trans (ih' B₀ C₀ hB₀ hC hB hC₀)

end Export.SurfacePair

end
