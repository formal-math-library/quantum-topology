import Canon.Bridge.Proofs.Kirby.BlowUp
import Canon.Bridge.Proofs.Kirby.SphereDiffeo
import Canon.Bridge.Proofs.Lescop.Family
import Canon.Bridge.Proofs.Lescop.KnotZeta
import Canon.Bridge.Proofs.Lescop.TwistComplement
import Canon.Kirby.FennRourke
import Canon.Lemmas.Knot.StereographicParallel
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Lescop.TwistFamily
import Canon.Lemmas.LinkPoly.JonesEmptyLink
import Canon.Lemmas.Links2.Proofs.Kirby.TwistIsotopy

/-!
# Twist data of a blow-down

A Fenn–Rourke blow-down is read in space on a link with an auxiliary knot that links every
component once.  The numerators of the Alexander–Conway functions of the sublinks of this link
and of its twisted image are two potential families, and the twist of the complement ties their
sums of all components, so that there are twist data for the blow-down.

## Main results

* `Knot.Link.exists_twistData`: twist data of a link with a component on the great circle.
* `Kirby.IsFennRourkeBlowDown.exists_twistData`: twist data of a blow-down.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric Function Finset Real

namespace Canon.Link

/-- A part of a link, numbered by an injection, has sublinks isotopic to those of the link. -/
theorem isIsotopic_sublink_map {M M' : Link} (e : Fin M'.numComponents ↪ Fin M.numComponents)
    (h : ∀ i, M'.curve i = M.curve (e i)) (C : Finset (Fin M'.numComponents)) :
    (M'.sublink C).IsIsotopic (M.sublink (C.map e)) := by
  let O := (C.map e).orderIsoOfFin rfl
  let f : Fin C.card → Fin (C.map e).card := fun a =>
    O.symm ⟨e (C.orderEmbOfFin rfl a), mem_map_of_mem e (C.orderEmbOfFin_mem rfl a)⟩
  have hinj : Injective f := fun a b hab => (C.orderEmbOfFin rfl).injective
    (e.injective (congrArg Subtype.val (O.symm.injective hab)))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp⟩),
    .refl, fun _ => .id, fun a t => ?_⟩
  show M'.curve (C.orderEmbOfFin rfl a) t = M.curve ((C.map e).orderEmbOfFin rfl (f a)) t
  rw [h, ← Finset.coe_orderIsoOfFin_apply]
  exact congrFun (congrArg M.curve (congrArg Subtype.val (O.apply_symm_apply
    ⟨e (C.orderEmbOfFin rfl a), mem_map_of_mem e (C.orderEmbOfFin_mem rfl a)⟩)).symm) t

/-- The numerator of the sublink of all components is a symmetrised Alexander polynomial of the
link. -/
theorem IsSublinkNumerator.isSymmetrisedAlexanderPolynomial {M : Link}
    {q : AddMonoidAlgebra ℤ (Fin M.numComponents → ℚ)} (h : M.IsSublinkNumerator univ q) :
    M.IsSymmetrisedAlexanderPolynomial q := by
  obtain ⟨p, -, hp, -, rfl⟩ := h
  have key : ∀ (A B : Link) (hn : A.numComponents = B.numComponents),
      (∀ i, A.curve i = B.curve (i.cast hn)) → ∀ r, A.IsSymmetrisedAlexanderPolynomial r →
        B.IsSymmetrisedAlexanderPolynomial
          (AddMonoidAlgebra.mapDomain (fun v => extend (Fin.cast hn) v 0) r) := by
    rintro ⟨n, c, _, _, _, _⟩ ⟨n', c', _, _, _, _⟩ hn hc r hr
    dsimp only at hn hc r
    subst hn
    obtain rfl : c = c' := funext hc
    rw [show (fun v : Fin n → ℚ => extend (Fin.cast rfl) v 0) = id from funext fun v =>
      funext fun i => (Fin.cast_injective _).extend_apply v 0 i,
      show AddMonoidAlgebra.mapDomain id r = r from
        congrArg AddMonoidAlgebra.ofCoeff Finsupp.mapDomain_id]
    exact hr
  have hσ : ⇑((univ : Finset (Fin M.numComponents)).orderEmbOfFin rfl) =
      Fin.cast (card_fin _) :=
    (orderEmbOfFin_unique rfl (fun _ => mem_univ _) fun a b hab => hab).symm
  rw [hσ]
  exact key (M.sublink univ) M (card_fin _)
    (fun i : Fin (univ : Finset (Fin M.numComponents)).card =>
      congrArg M.curve (congrFun hσ i)) p hp

end Canon.Link

namespace Knot

/-- `ζ` of the plane circle. -/
theorem hasZeta_unknot : unknot.toPeriodOne.HasZeta (-1 / 24) := by
  obtain ⟨D, o, hD⟩ := Diagram.PD.exists_presents Diagram.Example.roundPlane
  have hc : D.numCrossings = 0 := by
    rw [hD.numCrossings_eq, Diagram.PlaneDiagram.crossingNumber_eq_zero_iff,
      Diagram.Example.roundPlane_crossings]
  have hl : D.loops ≤ 1 := by
    rw [hD.loops_eq]
    exact (Finite.card_subtype_le _).trans (Nat.card_fin 1).le
  have h := Lescop.hasZeta_of_isDiagramOf_knot
    (hD.isDiagramOf Diagram.Example.roundPlane_isProjectionOf_unknot)
  rw [LinkPoly.symmetrizedAlexander_eq_one_of_numCrossings_eq_zero D o hc hl] at h
  have h0 : Lescop.secondDerivative 1 = 0 := by
    rw [Lescop.secondDerivative, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]
    simp
  rw [h0] at h
  norm_num at h ⊢
  exact h

namespace Link

open Lescop

variable {N : ℕ} {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) N} {u : Fin N} {ε : ℤ}

/-- **Twist data of a link with a component on the great circle.** The other components are
numbered by `κ`, one of them having linking number one with the component on the great circle
and linking all those that the latter does not. -/
theorem exists_twistData {κ : Type} [Fintype κ] [DecidableEq κ]
    (hu : ∀ t, (K.toSphere u t : EuclideanSpace ℝ (Fin 4)) = !₂[cos t, sin t, 0, 0])
    (hK : ∀ i t, K'.toSphere i t = Kirby.fullTwistSphere (-ε) (K.toSphere i t))
    (g : Option κ ≃ Fin N) (hg : g none = u) {e : Matrix κ κ ℤ} {l : κ → ℤ}
    (hl : ∀ i, K.toSphere.sphereLinkingNumber u (g (some i)) = l i)
    (he : ∀ i j, i ≠ j → K.toSphere.sphereLinkingNumber (g (some i)) (g (some j)) = e i j)
    {a : κ} (ha : l a = 1) (hlink : ∀ i, i ≠ a → l i ≠ 0 ∨ e i a ≠ 0) :
    ∃ T : TwistData e l ε,
      (∀ C : Finset (Option κ), C.Nonempty →
        (K.toPeriodOne.sublink (C.map g.toEmbedding)).HasZeta (T.source.zeta C)) ∧
      ∀ C : Finset κ, C.Nonempty →
        (K'.toPeriodOne.sublink (C.map (Embedding.some.trans g.toEmbedding))).HasZeta
          (T.target.zeta C) := by
  classical
  obtain ⟨F₀, hF₀⟩ := K.toPeriodOne.exists_potentialFamily
    (fun x y => K.toSphere.sphereLinkingNumber x y)
    fun i j h => sphereLinkingNumber_toSphere_eq_toPeriodOne K h
  obtain ⟨G₀, hG₀⟩ := K'.toPeriodOne.exists_potentialFamily
    (fun x y => K'.toSphere.sphereLinkingNumber x y)
    fun i j h => sphereLinkingNumber_toSphere_eq_toPeriodOne K' h
  have hl' : ∀ i, K.toSphere.sphereLinkingNumber (g (some i)) u = l i := fun i => by
    rw [sphereLinkingNumber_symm, hl]
  obtain ⟨F, hF⟩ := F₀.exists_comap g.toEmbedding (consMatrix e l ε) fun i j hij => by
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hij
    · exact (hl j).symm.trans (congrArg (K.toSphere.sphereLinkingNumber · _) hg.symm)
    · exact (hl' i).symm.trans (congrArg (K.toSphere.sphereLinkingNumber _) hg.symm)
    · exact (he i j fun e' => hij (congrArg some e')).symm
  obtain ⟨G, hG⟩ := G₀.exists_comap g.toEmbedding (consMatrix (blowDownMatrix e l ε) l ε)
    fun i j hij => by
      refine Eq.trans ?_
        (Kirby.sphereLinkingNumber_twistedLink hu hK (g.injective.ne hij)).symm
      rcases i with _ | i <;> rcases j with _ | j
      · exact absurd rfl hij
      · rw [hg, hl, sphereLinkingNumber_self]
        simp [consMatrix]
      · rw [hg, hl', sphereLinkingNumber_self]
        simp [consMatrix]
      · rw [he i j fun e' => hij (congrArg some e'), hl, hl']
        simp only [consMatrix, blowDownMatrix]
        ring
  have hp := (hF₀ univ ⟨u, mem_univ u⟩).1.isSymmetrisedAlexanderPolynomial
  have hq := (hG₀ univ ⟨u, mem_univ u⟩).1.isSymmetrisedAlexanderPolynomial
  have hA := isSymmetrisedAlexanderPolynomial_twist hu hK hp
  have htr : ∀ p : AddMonoidAlgebra ℤ (Fin N → ℚ),
      AddMonoidAlgebra.mapDomain (compExponent g) (AddMonoidAlgebra.mapDomain
        (fun v i => v i + (-ε * K.toSphere.sphereLinkingNumber u i : ℤ) * v u) p) =
      AddMonoidAlgebra.mapDomain (partTwist l ε univ)
        (AddMonoidAlgebra.mapDomain (compExponent g) p) := fun p => by
    rw [mapDomain_mapDomain, mapDomain_mapDomain]
    refine congrArg (fun f => AddMonoidAlgebra.mapDomain f p) (funext fun v => funext fun o => ?_)
    rcases o with _ | i
    · simp [partTwist_apply, hg]
    · simp only [comp_apply, compExponent_apply, partTwist_apply, mem_univ, if_true,
        Option.elim_some, hg, hl]
      push_cast
      ring
  have huniv : (univ : Finset (Option κ)).map g.toEmbedding = univ := map_univ_equiv g
  obtain ⟨T, hT, hT'⟩ := Lescop.exists_twistData F G ha hlink (by
    rw [hG, hF, huniv]
    rcases hA.eq_or_eq_neg hq with h | h
    · exact Or.inl ((congrArg (AddMonoidAlgebra.mapDomain _) h).trans (htr _))
    · refine Or.inr ((congrArg (AddMonoidAlgebra.mapDomain _) h).trans ?_)
      exact (map_neg (AddMonoidAlgebra.mapDomainRingHom ℤ _) _).trans (congrArg _ (htr _)))
  refine ⟨T, fun C hC => ?_, fun C hC => ?_⟩
  · rw [PotentialFamily.zeta, hT, hF, Lescop.linkZeta_mapDomain_comp]
    exact (hF₀ _ hC.map).2
  · rw [PotentialFamily.zeta, hT', Lescop.linkZeta_mapDomain_comp, hG,
      Lescop.linkZeta_mapDomain_comp, Finset.map_map]
    exact (hG₀ _ hC.map).2

end Link

end Knot

namespace Kirby

open Lescop

variable {m n : ℕ} {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Twist data of a blow-down.** Links of space isotopic to the two links, twist data on their
linking numbers with an auxiliary knot, and `ζ` of the sublinks read from them. -/
theorem IsFennRourkeBlowDown.exists_twistData (h : IsFennRourkeBlowDown L L') :
    ∃ (k : Fin m) (f : Fin n ↪ Fin m) (σ : Option (Fin n) ≃ Fin m)
      (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m)
      (L₀' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (T : TwistData (auxMatrix ((L.toLink.linkingMatrix L.framing).submatrix f f))
        (auxVector fun a => L.toLink.linkingMatrix L.framing k (f a)) (L.framing k)),
      Set.range f = {k}ᶜ ∧ (L.framing k = 1 ∨ L.framing k = -1) ∧ σ none = k ∧
      (∀ a, σ (some a) = f a) ∧ L.toLink.IsotopicB L₀.toSphere ∧
      L'.toLink.IsotopicB L₀'.toSphere ∧
      (∀ a b, L'.toLink.linkingMatrix L'.framing a b =
        L.toLink.linkingMatrix L.framing (f a) (f b) - L.framing k *
          L.toLink.linkingMatrix L.framing (f a) k * L.toLink.linkingMatrix L.framing k (f b)) ∧
      T.source.zeta {none} = -1 / 24 ∧
      (∀ J : Finset (Option (Fin n)), J.Nonempty →
        (L₀.toPeriodOne.sublink (J.map σ.toEmbedding)).HasZeta
          (T.source.zeta (J.map Embedding.some.optionMap))) ∧
      ∀ J : Finset (Fin n), J.Nonempty →
        (L₀'.toPeriodOne.sublink J).HasZeta (T.target.zeta (J.map .some)) := by
  classical
  obtain ⟨k, ι, ψ, hrange, hε, hψ, hcirc, hL'⟩ := h
  have hι : ∀ i, ι i ≠ k := fun i => (hrange.le ⟨i, rfl⟩ :)
  have hM := linkingMatrix_apply_of_fullTwist L.toLink L'.toLink L.framing L'.framing k ι ψ hι
    hψ hcirc (fun i => (hL' i).1) fun i => (hL' i).2
  obtain ⟨M', hMM', hM'k, hM'p, -, hM'N⟩ :=
    exists_isotopicB_twistPosition (M := L.toLink.mapDiffeo ψ) (k := k) hcirc hι
      (N := L'.toLink) (a := -L.framing k) fun i t => (hL' i).1 t
  have hLM : L.toLink.IsotopicB M' :=
    (Knot.Link.isotopicB_mapDiffeo_sphere L.toLink ψ hψ).symm.trans hMM'
  obtain ⟨L₀, rfl, hproj⟩ := M'.exists_toSphere_eq hM'p
  obtain ⟨K, hKL, hK1⟩ := L₀.exists_linkingVector fun _ => 1
  have hKu : ∀ t, (K.toSphere k.castSucc t : EuclideanSpace ℝ (Fin 4)) =
      !₂[cos t, sin t, 0, 0] := fun t => by
    rw [Knot.Link.toSphere_apply, hKL, ← Knot.Link.toSphere_apply, hM'k]
  obtain ⟨Z, hZ⟩ := exists_twistedLink hKu (-L.framing k)
  have hpole : fullTwistSphere (-L.framing k) Knot.spherePole = Knot.spherePole := Subtype.ext
    (fullTwist_of_eq_zero _ (by simp [Knot.spherePole]) (by simp [Knot.spherePole]))
  obtain ⟨K', rfl, -⟩ := Knot.Link.exists_toSphere_eq Z fun i t e =>
    Knot.stereoInv_ne_spherePole (K i t)
      (fullTwistSphere_injective _ ((hZ i t).symm.trans (e.trans hpole.symm)))
  obtain ⟨σ, hσ, hσ'⟩ := exists_optionEquiv_of_range_eq hrange
  let g : Option (Option (Fin n)) ≃ Fin (m + 1) :=
    (Equiv.swap none (some none)).trans ((Equiv.optionCongr σ).trans finSuccEquivLast.symm)
  have hg : g none = k.castSucc := by simp [g, hσ]
  have hg0 : g (some none) = Fin.last m := by simp [g]
  have hgs : ∀ a, g (some (some a)) = (ι a).castSucc := fun a => by
    simp [g, Equiv.swap_apply_of_ne_of_ne, hσ']
  have hold : ∀ a b : Fin m, a ≠ b → K.toSphere.sphereLinkingNumber a.castSucc b.castSucc =
      L.toLink.linkingMatrix L.framing a b := fun a b hab => by
    rw [Knot.Link.linkingMatrix_apply_of_ne _ _ hab, hLM.sphereLinkingNumber_eq,
      show L₀.toSphere = K.toSphere.sublink Fin.castSuccEmb from
        Knot.Link.ext fun i t => congrArg Knot.stereoInv (hKL i t).symm,
      Knot.Link.sphereLinkingNumber_sublink]
    rfl
  have hnew : ∀ b : Fin m, K.toSphere.sphereLinkingNumber b.castSucc (Fin.last m) = 1 := fun b => by
    rw [Knot.Link.sphereLinkingNumber_symm, hK1]
  obtain ⟨T, hT, hT'⟩ := Knot.Link.exists_twistData hKu hZ g hg
    (e := auxMatrix ((L.toLink.linkingMatrix L.framing).submatrix ι ι))
    (l := auxVector fun a => L.toLink.linkingMatrix L.framing k (ι a))
    (fun o => by
      rcases o with _ | a
      · rw [hg0, hnew]; rfl
      · rw [hgs, hold _ _ (hι a).symm]; rfl)
    (fun o o' h => by
      rcases o with _ | a <;> rcases o' with _ | b
      · exact absurd rfl h
      · rw [hg0, hgs, hK1]; rfl
      · rw [hg0, hgs, hnew]; rfl
      · rw [hgs, hgs, hold _ _ (ι.injective.ne fun e => h (congrArg some e))]; rfl)
    (a := none) rfl fun o ho => by
      rcases o with _ | a
      · exact absurd rfl ho
      · exact Or.inr one_ne_zero
  let L₀' := K'.sublink (ι.trans Fin.castSuccEmb)
  have hsrc : ∀ J : Finset (Option (Fin n)), J.Nonempty →
      (L₀.toPeriodOne.sublink (J.map σ.toEmbedding)).HasZeta
        (T.source.zeta (J.map Embedding.some.optionMap)) := fun J hJ => by
    have hmap : (J.map σ.toEmbedding).map Fin.castSuccEmb =
        (J.map Embedding.some.optionMap).map g.toEmbedding := by
      rw [map_map, map_map]
      refine congrArg (J.map ·) (Embedding.ext fun o => ?_)
      rcases o with _ | a
      · exact (congrArg Fin.castSucc hσ).trans hg.symm
      · exact (congrArg Fin.castSucc (hσ' a)).trans (hgs a).symm
    have hiso : ∀ C : Finset (Fin (m + 1)), (J.map σ.toEmbedding).map Fin.castSuccEmb = C →
        (L₀.toPeriodOne.sublink (J.map σ.toEmbedding)).IsIsotopic (K.toPeriodOne.sublink C) := by
      rintro C rfl
      exact Canon.Link.isIsotopic_sublink_map (M := K.toPeriodOne) (M' := L₀.toPeriodOne)
        Fin.castSuccEmb (fun i => funext fun t => (hKL i _).symm) _
    exact (hT _ hJ.map).of_isIsotopic (hiso _ hmap).symm
  refine ⟨k, ι, σ, L₀, L₀', T, hrange, hε, hσ, hσ', hLM, hM'N L₀'.toSphere fun i t => ?_, hM,
    ?_, hsrc, fun J hJ => ?_⟩
  · show (K'.toSphere (ι i).castSucc t : EuclideanSpace ℝ (Fin 4)) = _
    rw [hZ, coe_fullTwistSphere, Knot.Link.toSphere_apply, hKL, ← Knot.Link.toSphere_apply]
  · have h1 := hT {none} (singleton_nonempty _)
    let c : Fin 1 ↪ Fin (m + 1) := ⟨fun _ => k.castSucc, fun _ _ _ => Subsingleton.elim _ _⟩
    have he : (univ : Finset (Fin 1)).map c =
        ({none} : Finset (Option (Option (Fin n)))).map g.toEmbedding := by
      rw [map_singleton, univ_unique, map_singleton]
      exact congrArg singleton hg.symm
    have hiso : ∀ C : Finset (Fin (m + 1)), (univ : Finset (Fin 1)).map c = C →
        (K.toPeriodOne.sublink C).IsIsotopic Knot.unknot.toPeriodOne := by
      rintro C rfl
      refine (Canon.Link.isIsotopic_sublink_map (M := K.toPeriodOne)
        (M' := Knot.unknot.toPeriodOne) c (fun i => funext fun t => ?_) univ).symm.trans
        ⟨finCongr (card_fin 1), .refl, fun _ => .id, fun i t => rfl⟩
      show Knot.unknotCurve (2 * π * t) = K k.castSucc (2 * π * t)
      rw [hKL, hproj, hM'k]
      simp [Knot.stereoProj, Knot.unknotCurve]
    exact (Canon.Link.existsUnique_hasZeta _ one_ne_zero).unique (h1.of_isIsotopic (hiso _ he))
      Knot.hasZeta_unknot
  · have hmap : J.map (ι.trans Fin.castSuccEmb) =
        (J.map Embedding.some).map (Embedding.some.trans g.toEmbedding) := by
      rw [map_map]
      exact congrArg (J.map ·) (Embedding.ext fun a => (hgs a).symm)
    have hiso : ∀ C : Finset (Fin (m + 1)), J.map (ι.trans Fin.castSuccEmb) = C →
        (L₀'.toPeriodOne.sublink J).IsIsotopic (K'.toPeriodOne.sublink C) := by
      rintro C rfl
      exact Canon.Link.isIsotopic_sublink_map (M := K'.toPeriodOne) (M' := L₀'.toPeriodOne)
        (ι.trans Fin.castSuccEmb) (fun i => rfl) J
    exact (hT' _ hJ.map).of_isIsotopic (hiso _ hmap).symm

end Kirby

end
