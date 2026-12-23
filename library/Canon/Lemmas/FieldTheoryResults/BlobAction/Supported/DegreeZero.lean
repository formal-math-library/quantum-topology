/-
Homeomorphisms supported in a tame ball act trivially on the skein classes.
-/
import Canon.Lemmas.BlobComplex.SignedComplexZero
import Canon.Lemmas.FieldTheoryResults.BlobAction.Supported.Homotopy
import Canon.Lemmas.FieldTheoryResults.BlobAction.Supported.Lift

/-!
# Degree zero

Finitely many fields split along a small perturbation of the boundary of a tame ball, so a
homeomorphism supported inside such a ball moves every chain of degree zero by a boundary.

## Main results

* `FieldTheoryResults.BlobAction.supportedLabels_zero_of_forall_isSome`: fields that split leave room.
* `FieldTheoryResults.BlobAction.blobMap_sub_self_mem_range_boundary`: invariance in degree zero.
-/

open Set Topology CategoryTheory BlobComplex BlobComplex.SystemOfFields
  BlobComplex.SystemOfFields.LocalRelations ChainFactorization

universe w

noncomputable section

namespace FieldTheoryResults.BlobAction

variable {n : ℕ} {S : SystemOfFields (n + 1)} {K : Type w} [CommRing K] (U : S.LocalRelations K)
  {M : Manifold (n + 1)} {c : S.Field M.boundary}

/-- A combination of fields that split along a decomposition with the supporting ball as a
component is the field of a diagram without blobs that leaves room for the ball. -/
theorem supportedLabels_zero_of_forall_isSome {f : homeoRelBoundary M} {D : GluedBlob M}
    {M₀ : Manifold (n + 1)} {h : GluingSequence M₀ M} (hs : IsSupportedAt f D h)
    {x : S.LinearFields K M} (hc : x ∈ S.withBoundary K M c)
    (hsplit : ∀ w ∈ x.support, ∃ v, S.glueAlong h v = some w) :
    x ∈ supportedLabels U c f D (Fin.elim0 : Fin 0 → GluedBlob M) := by
  classical
  choose v hv using hsplit
  have hy : S.glueLinear K h (∑ w ∈ x.support.attach, Finsupp.single (v w.1 w.2) (x w.1)) = x := by
    rw [map_sum]
    refine (Finset.sum_congr rfl fun w _ => ?_).trans
      ((x.support.sum_attach fun w => Finsupp.single w (x w)).trans (Finsupp.sum_single x))
    simp [SystemOfFields.glueLinear, hv w.1 w.2]
  refine Submodule.subset_span ⟨hc, fun i => i.elim0, fun ⟨i, _⟩ => i.elim0, M₀, h, _, hs,
    fun i => i.elim0, fun a ha => ?_, hy.symm, fun i => i.elim0⟩
  obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum ha)
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hw), hv w.1 w.2]
  rfl

/-- **Invariance in degree zero**: let a ball be cut out of `M` by one gluing, with the seams and
the rest of the boundary as a decomposition of the boundary, and let `f` be the identity off a
closed set inside the open ball.  Then `f_*` moves every chain of degree zero by a boundary. -/
theorem blobMap_sub_self_mem_range_boundary {P R : Manifold (n + 1)} (hP : P.IsBall)
    (g : Gluing (P.sum R) M) (R' : Manifold n)
    (hb : GluingSequence ((g.seam.sum g.seam).sum R') (P.sum R).boundary)
    (hb' : GluingSequence R' M.boundary) (hseam : ∀ p, hb.proj (Sum.inl p) = g.seams p)
    (hrest : ∀ r, (hb'.proj r).1 = g.proj (hb.proj (Sum.inr r)).1)
    (f : homeoRelBoundary M) {Q : Set M} (hQc : IsClosed Q) (hfix : ∀ x ∉ Q, f x = x)
    (hQ : ∀ x ∈ Q, ∃ p ∉ P.boundarySet, g.proj (Sum.inl p) = x)
    (z : (U.gluedBlobComplex M c).X 0) :
    ((U.blobMap f.1 c c (S.map_boundaryMap_eq_self _ f.2 c)).f 0).hom z - z ∈
      LinearMap.range ((U.gluedBlobComplex M c).d 1 0).hom := by
  classical
  obtain ⟨x, hx, rfl⟩ := SignedComplex.exists_eq_gen_zero (fun _ B => U.gluedBlobLabels M c B)
    (fun B σ => U.gluedBlobLabels_comp_perm M c B σ) z
  have hxc : x ∈ S.withBoundary K M c := Submodule.span_le.2 (fun _ hy => hy.1) hx
  let e : P.sum R ≃ₜ P.sum R := Homeomorph.refl _
  let h₀ : GluingSequence (P.sum R) M := .glue g (.homeo (Homeomorph.refl M))
  let A : Set M := (range (interiorMap h₀ e))ᶜ
  have hA : IsCompact A :=
    (isOpenEmbedding_interiorMap h₀ e).isOpen_range.isClosed_compl.isCompact
  let near : Set {φ : C(M, M) // IsHomeomorph φ} := {φ | MapsTo φ.1 A Qᶜ}
  have hnear : IsOpen near :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hA hQc.isOpen_compl).preimage continuous_subtype_val
  have hne : near.Nonempty := ⟨⟨ContinuousMap.id M, IsHomeomorph.id⟩, fun y hy hyQ => by
    obtain ⟨p, hp, hpy⟩ := hQ _ hyQ
    exact hy ⟨⟨p, hp⟩, hpy⟩⟩
  obtain ⟨φ, hφ, hφA⟩ := (S.exists_dense_splittable g R' hb hb' hseam hrest x.support.card
    fun i => (x.support.equivFin.symm i).1).exists_mem_open hnear hne
  let h : GluingSequence (P.sum R) M := .glue g (.homeo φ.2.homeomorph)
  have hQ' : Q ⊆ range (interiorMap h e) := fun y hy => by
    obtain ⟨y', rfl⟩ := φ.2.surjective y
    obtain ⟨p, hp⟩ : y' ∈ range (interiorMap h₀ e) :=
      Classical.byContradiction fun hA' => hφA hA' hy
    exact ⟨p, congrArg φ.1 hp⟩
  have hs := isSupportedAt_of_subset_image h hP e f hQc hfix hQ'
  set D : GluedBlob M := parametrisations fun p => h.proj (e (Sum.inl p)) with hD
  have hx' : x ∈ supportedLabels U c f D (Fin.elim0 : Fin 0 → GluedBlob M) :=
    supportedLabels_zero_of_forall_isSome U hs hxc fun w hw => by
      obtain ⟨v, hv⟩ := hφ (x.support.equivFin ⟨w, hw⟩)
      exact ⟨v, by simpa using hv⟩
  refine ⟨(supportedHomotopyHom U c f D 0).hom (SignedComplex.gen _
    (fun B σ => supportedLabels_comp_perm U c f D B σ) (Fin.elim0 : Fin 0 → GluedBlob M) x), ?_⟩
  refine Eq.trans ?_ (sub_eq_of_eq_add (blobMap_gen_of_supported U c f D hx')).symm
  exact boundary_prependMap_gen_zero _ _ (fun B i => U.gluedBlobLabels_le M c B i) D
    (S.mapLinear K f.1 - LinearMap.id) (fun _ B _ hy => mapLinear_sub_mem_cons U B hy) hx'

end FieldTheoryResults.BlobAction

end
