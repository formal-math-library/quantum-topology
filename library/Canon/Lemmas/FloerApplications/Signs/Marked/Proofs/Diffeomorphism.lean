/-
Lemmas only: diffeomorphic marked diagrams have the same groups of the levels, from independence of
data and local independence of the complex structure.
-/
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.Biholomorphism
import Canon.Lemmas.FloerAnalysis.BP.RigidInvariance
import Canon.Lemmas.FloerAnalysis.CONT.ComplexStructurePath

/-!
# Diffeomorphisms and the groups of the levels

An orientation preserving diffeomorphism of pointed diagrams gives a deformation of the complex
structure with ends biholomorphic to the two diagrams.  If rigid diagrams have the same groups as
themselves for any two data and paths, and at parameters near a given one have those of the given
one in both directions, then, as the line is connected, the two ends have the same groups, and with
them the two diagrams (Ozsváth and Szabó, Holomorphic disks, p.50).

## Main results

* `FarFloer.Signs.hasSameLineGroups_of_generic_pair`: one pair of generic paths is enough.
* `FarFloer.Signs.rel_of_areDiffeomorphic`: relations of diffeomorphic diagrams.
* `FarFloer.Signs.hasSameLineGroups_of_areDiffeomorphic`: the diffeomorphism case of the moves.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.BP
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarFloer.Signs

/-- **One pair of paths is enough.**  Let each of two diagrams have the same groups as itself for
any two data and paths.  They have the same groups if, for some data, every two generic sets of
paths contain a pair over which every system and levels of the second have counterparts on the
first. -/
theorem hasSameLineGroups_of_generic_pair {P Q : MarkedDiagram} (hP : HasSameLineGroups P P)
    (hQ : HasSameLineGroups Q Q) (A : AnalyticData P.1) (A' : AnalyticData Q.1)
    (h : ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧
        ∀ (o' : CoherentOrientation {K | A'.IsPath K} (torus (range ∘ Q.1.lower))
            (torus (range ∘ Q.1.upper))) (L' : Q.1.Generator → ℤ), Q.1.IsLevel Q.2 L' →
          ∃ (o : CoherentOrientation {K | A.IsPath K} (torus (range ∘ P.1.lower))
              (torus (range ∘ P.1.upper))) (L : P.1.Generator → ℤ) (κ : ℤ), P.1.IsLevel P.2 L ∧
            ∀ b, Nonempty
              (lineGroup P.1 P.2 o J L (b + κ) ≃+ lineGroup Q.1 Q.2 o' J' L' b)) :
    HasSameLineGroups P Q := fun B B' => by
  obtain ⟨G₀, G, hG₀, hG, hiso₀⟩ := hP B A
  obtain ⟨G', G₁, hG', hG₁, hiso₁⟩ := hQ A' B'
  obtain ⟨J, J', hJ, hJ', hiso⟩ := h G G' hG hG'
  refine ⟨G₀, G₁, hG₀, hG₁, fun I I' hI hI' o₁ L₁ hL₁ => ?_⟩
  obtain ⟨o', L', κ₁, hL', e₁⟩ := hiso₁ J' I' hJ' hI' o₁ L₁ hL₁
  obtain ⟨o, L, κ, hL, e⟩ := hiso o' L' hL'
  obtain ⟨o₀, L₀, κ₀, hL₀, e₀⟩ := hiso₀ I J hI hJ o L hL
  refine ⟨o₀, L₀, κ₁ + κ + κ₀, hL₀, fun b => ?_⟩
  rw [← add_assoc, ← add_assoc]
  exact ⟨((e₀ (b + κ₁ + κ)).some.trans (e (b + κ₁)).some).trans (e₁ b).some⟩

/-- The deformed diagrams of a rigid diagram are rigid. -/
theorem isRigid_diagramAt {D₀ : PointedDiagram} {S' : Type*} [TopologicalSpace S']
    [ChartedSpace ℂ S'] [RiemannSurface S'] (F : Beltrami.Deformation D₀.Surface S')
    {z : Finset D₀.Surface} (hR : IsRigid D₀ z) (t : ℝ) :
    IsRigid (F.diagramAt t) (F.pointsAt z t) :=
  hR.of_isPointedDiffeomorphism (e := (F.toBase t).symm)
    ⟨F.isOrientationPreservingOn_fromBase t, rfl, rfl, (range_comp _ _).symm⟩
    (Finset.coe_map (F.toBase t).symm.toEquiv.toEmbedding z).symm

/-- **Diffeomorphic diagrams are related** by a relation of marked diagrams that composes, relates
rigid diagrams to themselves and biholomorphic ones to each other, and is locally constant along
deformations. -/
theorem rel_of_areDiffeomorphic {Same : MarkedDiagram → MarkedDiagram → Prop}
    (htrans : ∀ {P Q R : MarkedDiagram}, Same P Q → Same Q R → Same P R)
    (hbihol : ∀ {E D : PointedDiagram} {σ : E.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D.Surface},
      range (fun i => range (σ ∘ E.lower i)) = range (range ∘ D.lower) →
      range (fun i => range (σ ∘ E.upper i)) = range (range ∘ D.upper) →
      σ '' range E.w = range D.w → ∀ {zE : Finset E.Surface} {z : Finset D.Surface},
        zE.map σ.toEquiv.toEmbedding = z → Same ⟨D, z⟩ ⟨D, z⟩ → Same ⟨E, zE⟩ ⟨D, z⟩)
    (hsame : ∀ P : MarkedDiagram, IsRigid P.1 P.2 → Same P P)
    (hlocal : ∀ (D₀ D₁ : PointedDiagram) (z : Finset D₀.Surface)
      (F : Beltrami.Deformation D₀.Surface D₁.Surface), IsRigid D₀ z → ∀ t₀, ∀ᶠ t in 𝓝 t₀,
        Same ⟨F.diagramAt t₀, F.pointsAt z t₀⟩ ⟨F.diagramAt t, F.pointsAt z t⟩ ∧
          Same ⟨F.diagramAt t, F.pointsAt z t⟩ ⟨F.diagramAt t₀, F.pointsAt z t₀⟩)
    (P Q : MarkedDiagram) (hP : IsRigid P.1 P.2) (hQ : IsRigid Q.1 Q.2)
    (h : PointedDiagram.AreDiffeomorphic P.1 (P.2 : Set P.1.Surface) Q.1
      (Q.2 : Set Q.1.Surface)) :
    Same P Q := by
  obtain ⟨D, z⟩ := P
  obtain ⟨D', z'⟩ := Q
  dsimp only at hP hQ h
  obtain ⟨e, he, hz⟩ := h
  obtain rfl : z' = z.map e.toEquiv.toEmbedding :=
    Finset.coe_injective (by rw [Finset.coe_map]; exact hz.symm)
  set F := Beltrami.Deformation.ofDiffeomorph e he.1 with hF
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, hw₀⟩ :=
    F.exists_biholomorph_diagramAt_zero (t := 0) Real.smoothTransition.zero
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, hw₁⟩ :=
    Beltrami.Deformation.exists_biholomorph_diagramAt_one e he (t := 1)
      Real.smoothTransition.one
  let at_ : ℝ → MarkedDiagram := fun t => ⟨F.diagramAt t, F.pointsAt z t⟩
  have hrefl : ∀ t, Same (at_ t) (at_ t) := fun t =>
    hsame _ (isRigid_diagramAt F hP t)
  -- the first end, read backwards
  have hback : ∀ {n n' : ℕ} {γ : Fin n → Circle → (F.diagramAt 0).Surface}
      {γ' : Fin n' → Circle → D.Surface}, range (fun i => range (σ₀ ∘ γ i)) = range (range ∘ γ') →
      range (fun i => range (σ₀.symm ∘ γ' i)) = range (range ∘ γ) := fun {n n' γ γ'} h => by
    rw [show (fun i => range (σ₀.symm ∘ γ' i)) = (σ₀.symm '' ·) ∘ (range ∘ γ') from
      funext fun i => range_comp _ _, range_comp, ← h, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    simp only [Function.comp_apply]
    rw [← range_comp]
    exact congrArg range (funext fun u => σ₀.symm_apply_apply (γ i u))
  have h₀ : Same ⟨D, z⟩ (at_ 0) := by
    refine hbihol (σ := σ₀.symm) (hback hl₀) (hback hu₀) ?_ ?_ (hrefl 0)
    · rw [← hw₀, image_image]
      simp
    · refine congrArg z.map (Embedding.ext fun q => σ₀.injective ?_)
      change σ₀ (σ₀.symm q) = σ₀ ((F.toBase 0).symm q)
      rw [σ₀.apply_symm_apply, hσ₀]
      exact ((F.toBase 0).apply_symm_apply q).symm
  have h₁ : Same (at_ 1) ⟨D', z.map e.toEquiv.toEmbedding⟩ := by
    refine hbihol hl₁ hu₁ hw₁ ?_ (hsame _ hQ)
    rw [Beltrami.Deformation.pointsAt, Finset.map_map]
    exact congrArg z.map (Embedding.ext fun q => (hσ₁ _).trans
      (congrArg e ((F.toBase 1).apply_symm_apply q)))
  let R : ℝ → ℝ → Prop := fun s t =>
    Same (at_ s) (at_ t) ∧ Same (at_ t) (at_ s)
  have hR : ∀ s t u, R s t → R t u → R s u := fun _ _ _ h h' =>
    ⟨htrans h.1 h'.1, htrans h'.2 h.2⟩
  have huniv : {s | R 0 s} = univ := IsClopen.eq_univ ⟨⟨?_⟩, ?_⟩ ⟨0, hrefl 0, hrefl 0⟩
  · exact htrans (htrans h₀ (show (1 : ℝ) ∈ {s | R 0 s} from huniv ▸ mem_univ 1).1) h₁
  · refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    filter_upwards [hlocal D D' z F hP s] with t ht h
    exact hs (hR _ _ _ h ⟨ht.2, ht.1⟩)
  · exact isOpen_iff_mem_nhds.2 fun s hs =>
      (hlocal D D' z F hP s).mono fun t ht => hR _ _ _ hs ht

/-- **Diffeomorphic diagrams have the same groups of the levels**, from independence of the data on
rigid diagrams and local independence of the parameter of a deformation. -/
theorem hasSameLineGroups_of_areDiffeomorphic
    (hsame : ∀ P : MarkedDiagram, IsRigid P.1 P.2 → HasSameLineGroups P P)
    (hlocal : ∀ (D₀ D₁ : PointedDiagram) (z : Finset D₀.Surface)
      (F : Beltrami.Deformation D₀.Surface D₁.Surface), IsRigid D₀ z → ∀ t₀, ∀ᶠ t in 𝓝 t₀,
        HasSameLineGroups ⟨F.diagramAt t₀, F.pointsAt z t₀⟩ ⟨F.diagramAt t, F.pointsAt z t⟩ ∧
          HasSameLineGroups ⟨F.diagramAt t, F.pointsAt z t⟩ ⟨F.diagramAt t₀, F.pointsAt z t₀⟩)
    (P Q : MarkedDiagram) (hP : IsRigid P.1 P.2) (hQ : IsRigid Q.1 Q.2)
    (h : PointedDiagram.AreDiffeomorphic P.1 (P.2 : Set P.1.Surface) Q.1
      (Q.2 : Set Q.1.Surface)) :
    HasSameLineGroups P Q :=
  rel_of_areDiffeomorphic (Same := HasSameLineGroups) HasSameLineGroups.trans
    hasSameLineGroups_of_biholomorph hsame hlocal P Q hP hQ h

end FarFloer.Signs

end
