/-
Habiro's Theorem 5.12 for manifolds over any model from the case of models on space.
-/
import Canon.Bridge.Proofs.Clasper.DiffeomorphTransport
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Clasper.CMove
import Canon.Clasper.PureBraidEquivalence
import Canon.Manifold3.Oriented
import Canon.Lemmas.Clasper.PureBraid

/-!
# `C_k`- and `P'_k`-equivalence over another model

An orientation-preserving diffeomorphism carries `C_k`-moves to `C_k`-moves and braid insertions
to braid insertions.  An oriented 3-manifold is, by the identity, one over a model on
`EuclideanSpace ℝ (Fin 3)`, so the comparison of the two relations reduces to such models.

## Main results

* `Clasper.Link.cEquivalent_mapDiffeomorph_iff`,
  `Clasper.Link.pEquivalentUpToIsotopy_mapDiffeomorph_iff`.
* `Clasper.Link.cEquivalent_iff_pEquivalent_of_euclidean`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

namespace GraphClasper

variable {γ : Set M} {γ' : Set M'}

/-- The image of a tree clasper is a tree clasper. -/
theorem IsTree.mapDiffeomorph {G : GraphClasper o γ} (h : G.IsTree) (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hor : o.Preserves o' Φ) (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ) :
    (G.mapDiffeomorph Φ hor hγ).IsTree := by
  obtain ⟨hc, hs⟩ := h
  refine ⟨?_, ?_⟩
  · rw [carrier_mapDiffeomorph]
    exact hc.image _ Φ.continuous.continuousOn
  · have he : Φ '' ((⋃ v, G.node v) ∪ ⋃ e, G.edge e) =
        (⋃ v, (G.mapDiffeomorph Φ hor hγ).node v) ∪ ⋃ e, (G.mapDiffeomorph Φ hor hγ).edge e := by
      simp only [GraphClasper.mapDiffeomorph, image_union, image_iUnion]
    rw [← he]
    exact (Φ.toHomeomorph.image _).symm.toHomotopyEquiv.simplyConnectedSpace

/-- The image of a strict graph clasper is strict. -/
theorem IsStrict.mapDiffeomorph {G : GraphClasper o γ} (h : G.IsStrict) (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hor : o.Preserves o' Φ) (hγ : ∀ x, Φ x ∈ γ' ↔ x ∈ γ) :
    (G.mapDiffeomorph Φ hor hγ).IsStrict :=
  ⟨h.1.mapDiffeomorph Φ hor hγ, h.2⟩

end GraphClasper

namespace Link

variable [T2Space M'] {a c : ℕ} {P : Fin a × Bool → M} {P' : Fin a × Bool → M'}
  {γ γ' : Link I M P c} {k : ℕ}

/-- An orientation-preserving diffeomorphism carries `C_k`-moves to `C_k`-moves. -/
theorem IsCMove.mapDiffeomorph [T2Space M] (h : γ.IsCMove o k γ') (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).IsCMove o' k (γ'.mapDiffeomorph Φ hP) := by
  obtain ⟨G, γ₁, ht, hst, hdeg, ⟨f, hf, harc, hcirc⟩, he⟩ := h
  have hγ : ∀ x, Φ x ∈ (γ.mapDiffeomorph Φ hP).carrier ↔ x ∈ γ.carrier :=
    γ.apply_mem_carrier_mapDiffeomorph_iff Φ hP
  refine ⟨G.mapDiffeomorph Φ hor hγ, γ₁.mapDiffeomorph Φ hP, ht.mapDiffeomorph Φ hor hγ,
    hst.mapDiffeomorph Φ hor hγ, hdeg,
    ⟨_, hf.mapDiffeomorph Φ hor hor' hγ, fun i t => ?_, fun j s => ?_⟩,
    he.mapDiffeomorph Φ hP⟩
  · simp [harc]
  · simp [hcirc]

/-- An orientation-preserving diffeomorphism carries `C_k`-equivalent links to `C_k`-equivalent
links. -/
theorem CEquivalent.mapDiffeomorph [T2Space M] (h : γ.CEquivalent o k γ') (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).CEquivalent o' k (γ'.mapDiffeomorph Φ hP) := by
  induction h with
  | rel A B hAB =>
    exact .rel _ _ (hAB.imp (fun h => h.mapDiffeomorph Φ hP hor hor')
      (fun h => h.mapDiffeomorph Φ hP))
  | refl A => exact .refl _
  | symm A B _ ih => exact ih.symm _ _
  | trans A B C _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- An orientation-preserving diffeomorphism carries the insertion of a braid to one. -/
theorem IsBraidInsertion.mapDiffeomorph {n : ℕ} {b : Braid.PureBraidGroup n}
    (h : γ.IsBraidInsertion o γ' b) (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hP : ∀ e, Φ (P e) = P' e)
    (hor : o.Preserves o' Φ) :
    (γ.mapDiffeomorph Φ hP).IsBraidInsertion o' (γ'.mapDiffeomorph Φ hP) b := by
  obtain ⟨β, i, hβ, hi, hio, hinj, hγ, hγ', harc, hcirc⟩ := h
  have hm : ∀ x, Φ x ∈ (Φ ∘ i) '' Braid.braidBox n ↔ x ∈ i '' Braid.braidBox n := fun x => by
    rw [image_comp]
    exact Φ.injective.mem_set_image
  refine ⟨β, Φ ∘ i, hβ, Φ.contMDiff.comp hi,
    fun p => Manifold.Orientation.PreservesAt.comp (hor _) (hio p)
      (Φ.mdifferentiable (by simp) _) (hi.mdifferentiable (by simp) p),
    fun x hx y hy e => hinj hx hy (Φ.injective e), ?_, ?_, fun j => ?_, fun j => ?_⟩
  · rw [carrier_mapDiffeomorph, image_comp, ← image_inter (f := ⇑Φ) Φ.injective, hγ, ← image_comp]
  · rw [carrier_mapDiffeomorph, image_comp, ← image_inter (f := ⇑Φ) Φ.injective, hγ', ← image_comp]
  · obtain ⟨φ, h0, hφ⟩ := harc j
    refine ⟨φ, h0, fun t ht => congrArg Φ (hφ t ?_)⟩
    simpa [hm] using ht
  · obtain ⟨φ, h0, hφ⟩ := hcirc j
    refine ⟨φ, h0, fun s hs => congrArg Φ (hφ s ?_)⟩
    simpa [hm] using hs

/-- An orientation-preserving diffeomorphism carries `P'_k`-equivalent links to `P'_k`-equivalent
links. -/
theorem PEquivalentUpToIsotopy.mapDiffeomorph (h : γ.PEquivalentUpToIsotopy k γ')
    (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) :
    (γ.mapDiffeomorph Φ hP).PEquivalentUpToIsotopy k (γ'.mapDiffeomorph Φ hP) := by
  obtain ⟨n, b, hb, γ₀, γ₀', h₀, h₀', hi⟩ := h.exists_isRelatedByBraid o
  exact IsRelatedByBraid.pEquivalentUpToIsotopy hb
    ⟨_, _, h₀.mapDiffeomorph Φ hP, h₀'.mapDiffeomorph Φ hP, hi.mapDiffeomorph Φ hP hor⟩

/-- Links are `C_k`-equivalent exactly when their images under an orientation-preserving
diffeomorphism are. -/
theorem cEquivalent_mapDiffeomorph_iff [T2Space M] (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).CEquivalent o' k (γ'.mapDiffeomorph Φ hP) ↔
      γ.CEquivalent o k γ' := by
  refine ⟨fun h => ?_, fun h => h.mapDiffeomorph Φ hP hor hor'⟩
  have hP' : ∀ e, Φ.symm (P' e) = P e := fun e => by rw [← hP e]; exact Φ.symm_apply_apply _
  have h' := h.mapDiffeomorph Φ.symm hP' hor' hor
  rwa [mapDiffeomorph_symm_mapDiffeomorph, mapDiffeomorph_symm_mapDiffeomorph] at h'

/-- Links are `P'_k`-equivalent exactly when their images under an orientation-preserving
diffeomorphism are. -/
theorem pEquivalentUpToIsotopy_mapDiffeomorph_iff [T2Space M] (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (hP : ∀ e, Φ (P e) = P' e) (hor : o.Preserves o' Φ) (hor' : o'.Preserves o Φ.symm) :
    (γ.mapDiffeomorph Φ hP).PEquivalentUpToIsotopy k (γ'.mapDiffeomorph Φ hP) ↔
      γ.PEquivalentUpToIsotopy k γ' := by
  refine ⟨fun h => ?_, fun h => h.mapDiffeomorph Φ hP hor⟩
  have hP' : ∀ e, Φ.symm (P' e) = P e := fun e => by rw [← hP e]; exact Φ.symm_apply_apply _
  have h' := h.mapDiffeomorph Φ.symm hP' hor'
  rwa [mapDiffeomorph_symm_mapDiffeomorph, mapDiffeomorph_symm_mapDiffeomorph] at h'

omit [T2Space M'] in
/-- The two relations agree in an oriented 3-manifold when they agree over models on space. -/
theorem cEquivalent_iff_pEquivalent_of_euclidean [Nonempty M] [ConnectedSpace M]
    (T : Manifold3.Oriented I M) (γ γ' : Link I M P c) {k : ℕ}
    (heucl : ∀ (J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H) [IsManifold J ∞ M]
      (S : Manifold3.Oriented J M) (δ δ' : Link J M P c),
      δ.CEquivalent S.orientation k δ' ↔ δ.PEquivalentUpToIsotopy k δ') :
    γ.CEquivalent T.orientation k γ' ↔ γ.PEquivalentUpToIsotopy k γ' := by
  have := T.t2Space
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [T.finrank_eq_three]; simp)
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq
    (by rw [T.finrank_eq_three, finrank_euclideanSpace_fin])
  let Φ := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e
  let o' : Manifold.Orientation (I.transContinuousLinearEquiv e) M :=
    Manifold.Orientation.ofOther (T.orientation.toOther.comap Φ.symm
      (Φ.symm.contMDiff.of_le (by simp))
      fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  have hor' : o'.Preserves T.orientation Φ.symm :=
    (o'.preserves_toOther_iff T.orientation Φ.symm).1
      (T.orientation.toOther.isOrientationPreserving_comap Φ.symm
        (Φ.symm.contMDiff.of_le (by simp))
        fun q => (Φ.symm.mfderivToContinuousLinearEquiv (by simp) q).bijective)
  have hor : T.orientation.Preserves o' Φ := hor'.diffeomorph_symm
  have hP : ∀ p, Φ (P p) = P p := fun _ => rfl
  rw [← cEquivalent_mapDiffeomorph_iff Φ hP hor hor',
    ← pEquivalentUpToIsotopy_mapDiffeomorph_iff Φ hP hor hor']
  exact heucl _ ⟨o', finrank_euclideanSpace_fin, T.t2Space, T.secondCountableTopology⟩ _ _

end Link

end Clasper
