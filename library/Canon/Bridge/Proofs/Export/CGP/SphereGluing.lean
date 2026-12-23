import Canon.Bridge.Proofs.Kirby.Equivalence
import Canon.Bridge.Proofs.Kirby.FennRourke
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Export.CGP.SphereGluing.Moves
import Canon.Lemmas.Manifold3.SurgeryMap

/-!
# Surgery gluings of the 3-sphere reduced by the calculus of Fenn and Rourke

Framed links with surgery maps into one manifold are Fenn–Rourke equivalent, by the theorem of
Fenn and Rourke of the bridge, and the moves carry surgery maps along.

## Main results

* `Export.SphereGluing.fennRourkeEquivalent_of_isSurgeryMap`
* `Export.SphereGluing.induction_on_moves`
-/

open scoped Manifold ContDiff
open Metric Knot Manifold3

noncomputable section

namespace Export.SphereGluing

open Manifold3.UnknotSurgery (S3)

/-- A surgery map exhibits the result of surgery on the framed link. -/
theorem isSurgery_of_isSurgeryMap {n : ℕ} {L : IntFramedLink (𝓡 3) S3 n} {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {T : Tube L.toLink}
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) {g : S3 → M}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 oM g) : Kirby.IsSurgery L M oM :=
  ⟨inferInstance, T, hf,
    Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hg.isOrientedDehnSurgery⟩

/-- **Two framed links with surgery maps into one manifold are Fenn–Rourke equivalent.** -/
theorem fennRourkeEquivalent_of_isSurgeryMap {m n : ℕ} {L : IntFramedLink (𝓡 3) S3 m}
    {L' : IntFramedLink (𝓡 3) S3 n} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {T : Tube L.toLink} {T' : Tube L'.toLink}
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i)
    (hf' : ∀ i, (T'.corePair i).sphereLinkingNumber 0 1 = L'.framing i) {g g' : S3 → M}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 oM g)
    (hg' : IsSurgeryMap (Manifold.sphereOrientation 3) T' 0 1 oM g') :
    Kirby.FennRourkeEquivalent L L' := by
  obtain ⟨F, a, hF⟩ := IntFramedLink.exists_isotopicB_ofPeriodOne L
  obtain ⟨G, b, hG⟩ := IntFramedLink.exists_isotopicB_ofPeriodOne L'
  obtain ⟨N, hN⟩ := F.exists_isSurgeryPresentation
  obtain ⟨N', hN'⟩ := G.exists_isSurgeryPresentation
  have h1 := (isSurgery_of_isSurgeryMap hf hg).areOrientedHomeomorphic_of_isSurgeryPresentation
    hN hF
  have h2 := (isSurgery_of_isSurgeryMap hf' hg').areOrientedHomeomorphic_of_isSurgeryPresentation
    hN' hG
  rw [Kirby.fennRourkeEquivalent_iff_eqvGen]
  exact (Kirby.eqvGen_iff_of_bridge (Q := @Kirby.IsFennRourkeMove)
    (fun a b h hF hG => h.isFennRourkeEquivalent_ofPeriodOne a b hF hG)
    (fun a b h => Kirby.eqvGen_of_spatial_isFennRourkeMove a b h) (x := ⟨m, L⟩) (y := ⟨n, L'⟩)
    (Kirby.isotopicB_numbering hF (Equiv.refl _))
    (Kirby.isotopicB_numbering hG (Equiv.refl _))).2
      ((hN.areOrientedHomeomorphic_iff_isFennRourkeEquivalent hN').1 (h1.symm.trans h2))

/-- **A framed link whose surgery gives the sphere reduces to the empty link.** -/
theorem fennRourkeEquivalent_zero {n : ℕ} {L : IntFramedLink (𝓡 3) S3 n}
    (E : IntFramedLink (𝓡 3) S3 0) {T : Tube L.toLink}
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) {g : S3 → S3}
    (hg : IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 (Manifold.sphereOrientation 3) g) :
    Kirby.FennRourkeEquivalent L E := by
  obtain ⟨T', -, hf'⟩ :=
    Tube.exists_preservesOrientation_sphereLinkingNumber_eq E.toLink E.framing
  refine fennRourkeEquivalent_of_isSurgeryMap hf hf' hg
    ((isSurgeryMap_fin_zero_iff (Manifold.sphereOrientation 3) T' 0 1
      (Manifold.sphereOrientation 3) id).2
      ⟨Homeomorph.refl _, fun _ => rfl, contMDiff_id, Manifold.Orientation.Preserves.id _⟩)

/-- **Induction on moves.**  A property of framed links with surgery maps onto the sphere holds
for all of them if it holds for the links without components, comes back along isotopies that
carry the surgery maps, and passes both ways between presentations that differ by a blow-down
that carries the surgery maps. -/
theorem induction_on_moves (P : ∀ n, IntFramedLink (𝓡 3) S3 n → (S3 → S3) → Prop)
    (hzero : ∀ (L : IntFramedLink (𝓡 3) S3 0) (g : S3 → S3),
      (∃ T : Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 (Manifold.sphereOrientation 3) g) →
      P 0 L g)
    (hisotopy : ∀ (m n : ℕ) (A : IntFramedLink (𝓡 3) S3 m) (B : IntFramedLink (𝓡 3) S3 n)
      (gA gB : S3 → S3) (e : Fin n ≃ Fin m) (ε : Fin n → Bool)
      (Φ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3), Manifold.IsSmoothlyIsotopicRefl Φ →
      (∃ T : Tube A.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = A.framing i) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 (Manifold.sphereOrientation 3) gA) →
      (∃ T : Tube B.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = B.framing i) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 (Manifold.sphereOrientation 3) gB) →
      (∀ i t, Φ (A.toLink (e i) (Link.flip (ε i) t)) = B.toLink i t) →
      (∀ i, B.framing i = A.framing (e i)) → (∀ y, gB (Φ y) = gA y) → P n B gB → P m A gA)
    (hcircle : ∀ (m n : ℕ) (A : IntFramedLink (𝓡 3) S3 m) (B : IntFramedLink (𝓡 3) S3 n)
      (gA gB : S3 → S3) (k : Fin m) (ι : Fin n ↪ Fin m) (ψ : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3),
      (∃ T : Tube A.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = A.framing i) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 (Manifold.sphereOrientation 3) gA) →
      (∃ T : Tube B.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = B.framing i) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 (Manifold.sphereOrientation 3) gB) →
      Set.range ι = {k}ᶜ → (A.framing k = 1 ∨ A.framing k = -1) →
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) ψ →
      (∀ t : ℝ, (ψ (A.toLink k t) : EuclideanSpace ℝ (Fin 4)) =
        !₂[Real.cos t, Real.sin t, 0, 0]) →
      (∀ i : Fin n,
        (∀ t : ℝ, (B.toLink i t : EuclideanSpace ℝ (Fin 4)) =
          Kirby.fullTwist (-A.framing k) (ψ (A.toLink (ι i) t))) ∧
        B.framing i =
          A.framing (ι i) - A.framing k * A.toLink.sphereLinkingNumber (ι i) k ^ 2) →
      (∀ y ∈ A.toLink.complement, gB (Kirby.fullTwistSphere (-A.framing k) (ψ y)) = gA y) →
      (P m A gA ↔ P n B gB))
    {n : ℕ} (L : IntFramedLink (𝓡 3) S3 n) (g : S3 → S3)
    (hL : ∃ T : Tube L.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
      IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 (Manifold.sphereOrientation 3) g) :
    P n L g := by
  let E : IntFramedLink (𝓡 3) S3 0 := ⟨CGP.emptyLink, fun i => i.elim0⟩
  obtain ⟨T, hf, hg⟩ := hL
  have hchain := fennRourkeEquivalent_zero E hf hg
  suffices h : ∀ x, Relation.ReflTransGen
      (fun a b : Σ k, IntFramedLink (𝓡 3) S3 k =>
        a.2.IsotopicB b.2 ∨ Kirby.IsFennRourkeMove a.2 b.2) x ⟨0, E⟩ → ∀ g,
      (∃ T : Tube x.2.toLink, (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = x.2.framing i) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) T 0 1 (Manifold.sphereOrientation 3) g) →
      P x.1 x.2 g from h ⟨n, L⟩ hchain g ⟨T, hf, hg⟩
  intro x hx
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => exact hzero E
  | @head x y hxy _ ih =>
    rintro g ⟨T, hf, hg⟩
    rcases hxy with hiso | ⟨k, ι, ψ, hι, hk, hψ, hψk, hb⟩ | ⟨k, ι, ψ, hι, hk, hψ, hψk, hb⟩
    · obtain ⟨e, ε, Φ, hΦ, hΦA, hfr, T', hf', hg'⟩ := exists_isSurgeryMap_of_isotopicB hiso hf hg
      exact hisotopy _ _ x.2 y.2 g _ e ε Φ hΦ ⟨T, hf, hg⟩ ⟨T', hf', hg'⟩ hΦA hfr
        (fun z => congrArg g (Φ.symm_apply_apply z)) (ih _ ⟨T', hf', hg'⟩)
    · obtain ⟨Ξ, gB, hΞ, hfix, hgΞ, hgB, hglue⟩ :=
        exists_isSurgeryMap_blowDown hι hk hψ hψk hb hf hg
      have hA : P x.1 x.2 (g ∘ Ξ) :=
        (hcircle _ _ x.2 y.2 _ gB k ι ψ hgΞ hgB hι hk hψ hψk hb hglue).2 (ih gB hgB)
      refine hisotopy _ _ x.2 x.2 g _ (Equiv.refl _) (fun _ => false) Ξ.symm hΞ.symm ⟨T, hf, hg⟩
        hgΞ (fun i t => ?_) (fun _ => rfl) (fun z => congrArg g (Ξ.apply_symm_apply z)) hA
      conv_lhs => rw [Link.flip]; simp only [Equiv.refl_apply, cond_false]; rw [← hfix i t]
      exact Ξ.symm_apply_apply _
    · obtain ⟨T', hf', hg'⟩ := exists_isSurgeryMap_blowUp hι hk hψ hψk hb hf hg
      exact (hcircle _ _ y.2 x.2 _ g k ι ψ ⟨T', hf', hg'⟩ ⟨T, hf, hg⟩ hι hk hψ hψk hb
        fun z _ => rfl).1 (ih _ ⟨T', hf', hg'⟩)

end Export.SphereGluing
