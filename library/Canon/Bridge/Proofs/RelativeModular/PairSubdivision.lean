/-
A common subdivision of two triangulations of a 3-manifold with a link made of edges.
-/
import Canon.Bridge.Proofs.Pachner.CommonSubdivision
import Canon.Bridge.Proofs.RelativeModular.CarriedGauge
import Canon.Bridge.Proofs.RelativeModular.LinkPolygon
import Canon.Bridge.Proofs.StateSum.FourManifold.CommonSubdivision
import Canon.Topology.ThreeManifold.Moise.Proofs.Straightening.PairHomeomorph

/-!
# The common subdivision of two triangulated pairs

Two triangulations of a closed oriented 3-manifold in which the same link is made of edges have,
up to renaming, a common subdivision linked to both by starrings of edges. A simplex of it lies in
the link for the one exactly when it does for the other, it has a cycle pushed to the two
fundamental chains, and along it the values of an additive homotopy invariant function of paths
differ by a gauge.

## Main results

* `TriangulationB.exists_plHomeomorph_pair`: the piecewise linear homeomorphism of the pairs.
* `TriangulationB.exists_linked_pair`: the common subdivision.
-/

open Function Set Module AbstractSimplicialComplex Canon.Stellar
open scoped Manifold

namespace TriangulationB

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M} {T T' : TriangulationB M}
  {ℓ : Set (Finset (Fin T.numVertices))} {ℓ' : Set (Finset (Fin T'.numVertices))}

/-- Two triangulations with the same link made of edges have piecewise linearly homeomorphic
pairs, by a map under which their homeomorphisms are homotopic. -/
theorem exists_plHomeomorph_pair [Nonempty M] (o : Manifold.Orientation (𝓡 3) M)
    (hℓ : T.IsLinkEdges ℓ) (hℓ' : T'.IsLinkEdges ℓ')
    (hlink : T'.toHomeomorph '' (Subtype.val ⁻¹' T'.edgePolygon ℓ') =
      T.toHomeomorph '' (Subtype.val ⁻¹' T.edgePolygon ℓ)) :
    ∃ (g : Canon.PLHomeomorph T'.complex T.complex)
      (G : C(T'.complex.stdRealization, T.complex.stdRealization)),
      (∀ y, (G y : Fin T.numVertices → ℝ) = g.toFun y) ∧
      (T'.toHomeomorph : C(T'.complex.stdRealization, M)).Homotopic
        ((T.toHomeomorph : C(T.complex.stdRealization, M)).comp G) ∧
      g.toFun '' T'.edgePolygon ℓ' = T.edgePolygon ℓ := by
  classical
  have ext : ∀ S : TriangulationB M, ∃ f : (Fin S.numVertices → ℝ) → M,
      (∀ y : S.complex.stdRealization, f y = S.toHomeomorph y) ∧
      BijOn f S.complex.stdRealization univ ∧ ContinuousOn f S.complex.stdRealization := fun S => by
    let f : (Fin S.numVertices → ℝ) → M := fun y =>
      if hy : y ∈ S.complex.stdRealization then S.toHomeomorph ⟨y, hy⟩ else Classical.arbitrary M
    have hf : ∀ y : S.complex.stdRealization, f y = S.toHomeomorph y := fun y => dif_pos y.2
    refine ⟨f, hf, ⟨mapsTo_univ _ _, fun a ha b hb h => ?_, fun q _ =>
      ⟨_, (S.toHomeomorph.symm q).2, (hf _).trans (S.toHomeomorph.apply_symm_apply q)⟩⟩, ?_⟩
    · rw [hf ⟨a, ha⟩, hf ⟨b, hb⟩] at h
      exact congrArg Subtype.val (S.toHomeomorph.injective h)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact S.toHomeomorph.continuous.congr fun y => (hf y).symm
  obtain ⟨f, hf, hfb, hfc⟩ := ext T'
  obtain ⟨g, hg, hgb, hgc⟩ := ext T
  have himg : ∀ {S : TriangulationB M} {φ : (Fin S.numVertices → ℝ) → M}
      {A : Set (Fin S.numVertices → ℝ)}, (∀ y : S.complex.stdRealization, φ y = S.toHomeomorph y) →
      A ⊆ S.complex.stdRealization → φ '' A = S.toHomeomorph '' (Subtype.val ⁻¹' A) :=
    fun {S φ A} hφ hA => Subset.antisymm
      (fun q ⟨a, ha, e⟩ => ⟨⟨a, hA ha⟩, ha, (hφ ⟨a, hA ha⟩).symm.trans e⟩)
      fun q ⟨y, hy, e⟩ => ⟨y, hy, (hφ y).trans e⟩
  set K : Canon.Triangulation M := ⟨T'.numVertices, T'.complex, T'.toHomeomorph⟩
  set L : Canon.Triangulation M := ⟨T.numVertices, T.complex, T.toHomeomorph⟩
  have hK : K.geometricComplex.space = T'.complex.stdRealization := K.space_geometricComplex
  have hL : L.geometricComplex.space = T.complex.stdRealization := L.space_geometricComplex
  obtain ⟨τ, τi, hτ, hτi, hm, hmi, hl, hr, hτA, e, he, hee⟩ :=
    Manifold3.exists_piecewiseAffine_pair o o K.finite_faces_geometricComplex
      L.finite_faces_geometricComplex (f := f) (g := g) (by rwa [hK]) (by rwa [hL]) (by rwa [hK])
      (by rwa [hL]) hℓ'.isCellUnion_edgePolygon hℓ.isCellUnion_edgePolygon
      hℓ'.isLocallyTwoRays_edgePolygon hℓ.isLocallyTwoRays_edgePolygon (Homeomorph.refl M)
      (by rw [show ⇑(Homeomorph.refl M) = id from rfl, image_id, himg hf hℓ'.edgePolygon_subset,
        himg hg hℓ.edgePolygon_subset]; exact hlink)
  rw [hK] at hτ hm hl hee hmi
  rw [hL] at hτi hm hmi hr
  let G : C(T'.complex.stdRealization, T.complex.stdRealization) :=
    ⟨fun y => ⟨τ y, hm y.2⟩, (hτ.1.domRestrict).subtype_mk _⟩
  refine ⟨⟨τ, τi, hm, hmi, hl, hr, hτ, hτi⟩, G, fun y => rfl, ?_, hτA⟩
  have h : ((T.toHomeomorph : C(T.complex.stdRealization, M)).comp G) =
      (e : C(M, M)).comp (T'.toHomeomorph : C(T'.complex.stdRealization, M)) :=
    ContinuousMap.ext fun y => by
      change T.toHomeomorph ⟨τ y, _⟩ = e (T'.toHomeomorph y)
      rw [← hg ⟨τ y, hm y.2⟩, ← hf y]
      exact (hee _ y.2).symm
  rw [h]
  exact he.symm.comp
    (ContinuousMap.Homotopic.refl (T'.toHomeomorph : C(T'.complex.stdRealization, M)))

variable {oT : T.Orientation 3} {oT' : T'.Orientation 3}

/-- **The common subdivision of two triangulated pairs.** A complex linked to `T'` and, renamed by
`e`, to `T`: a simplex of it lies in the link for `T'` exactly when its renaming does for `T`, it
has a cycle pushed to the fundamental chains by every choice in the carriers, and the edge values
of a function of paths read at choices in the carriers differ along it by a gauge. -/
theorem exists_linked_pair [Nonempty M] (hT : oT.IsFundamental o) (hT' : oT'.IsFundamental o)
    (hℓ : T.IsLinkEdges ℓ) (hℓ' : T'.IsLinkEdges ℓ')
    (hlink : T'.toHomeomorph '' (Subtype.val ⁻¹' T'.edgePolygon ℓ') =
      T.toHomeomorph '' (Subtype.val ⁻¹' T.edgePolygon ℓ))
    {G : Type*} [AddCommGroup G] (ψ : ∀ {x y : M}, Path x y → G)
    (hψh : ∀ {x y : M} (γ γ' : Path x y), γ.Homotopic γ' → ψ γ = ψ γ')
    (hψt : ∀ {x y z : M} (γ : Path x y) (γ' : Path y z), ψ (γ.trans γ') = ψ γ + ψ γ')
    {d : Fin T.numVertices → Fin T.numVertices → G}
    {d' : Fin T'.numVertices → Fin T'.numVertices → G} (hd : T.HasEdgeValues ψ d)
    (hd' : T'.HasEdgeValues ψ d') :
    ∃ (A : Set (Finset (Label (Fin T'.numVertices))))
      (e : Label (Fin T'.numVertices) → Label (Fin T.numVertices))
      (c : (Fin 4 → Label (Fin T'.numVertices)) →₀ ℤ),
      Linked carrier (baseFaces T'.complex) (labelledFaces T'.complex) A ∧
      InjOn e (verts A) ∧
      Linked carrier (baseFaces T.complex) (labelledFaces T.complex) (Finset.image e '' A) ∧
      IsCycle A c ∧
      (∀ s ∈ A, s.Nonempty → ((∃ l ∈ ℓ', s.biUnion carrier ⊆ l) ↔
        ∃ l ∈ ℓ, (s.image e).biUnion carrier ⊆ l)) ∧
      ∀ (φ : Label (Fin T.numVertices) → Fin T.numVertices)
        (φ' : Label (Fin T'.numVertices) → Fin T'.numVertices),
        (∀ x, φ x ∈ carrier x) → (∀ x, φ' x ∈ carrier x) →
          push φ' c = topChain oT' ∧ push φ (push e c) = topChain oT ∧
          ∃ l : Label (Fin T'.numVertices) → G, ∀ s ∈ A, ∀ x ∈ s, ∀ y ∈ s,
            d (φ (e x)) (φ (e y)) = d' (φ' x) (φ' y) + l y - l x := by
  classical
  obtain ⟨g, cM, hcM, hH, hg⟩ := exists_plHomeomorph_pair o hℓ hℓ' hlink
  obtain ⟨A, e, p, c, hA', he, hA, hp, hlin, hsupp, hc, hφ', hψc⟩ :=
    hT.exists_common_cycle hT' g cM hcM hH
  have hcA' := hA'.carried_of_base
  have hcA := hA.carried_of_base
  have hface' : ∀ s ∈ A, s.Nonempty → s.biUnion carrier ∈ T'.faces := fun s hs hne =>
    (hcA' s hs).resolve_left (hne.biUnion fun y _ => carrier_nonempty y).ne_empty
  have hface : ∀ s ∈ A, s.Nonempty → (s.image e).biUnion carrier ∈ T.faces := fun s hs hne =>
    (hcA _ (mem_image_of_mem _ hs)).resolve_left
      ((hne.image e).biUnion fun y _ => carrier_nonempty y).ne_empty
  have hsub' : ∀ {s : Finset (Label (Fin T'.numVertices))} {x}, x ∈ s →
      carrier x ⊆ s.biUnion carrier := fun hx => Finset.subset_biUnion_of_mem carrier hx
  have hsub : ∀ {s : Finset (Label (Fin T'.numVertices))} {x}, x ∈ s →
      carrier (e x) ⊆ (s.image e).biUnion carrier :=
    fun hx => Finset.subset_biUnion_of_mem carrier (Finset.mem_image_of_mem e hx)
  refine ⟨A, e, c, hA', he, hA, hc, fun s hs hne => ?_, fun φ φ' hφ hφ'' =>
    ⟨hφ' φ' hφ'', hψc φ hφ, ?_⟩⟩
  · -- the barycentre of the simplex
    have hcard : (0 : ℝ) < s.card := by exact_mod_cast hne.card_pos
    set a : Label (Fin T'.numVertices) → ℝ := fun _ => (s.card : ℝ)⁻¹ with ha
    have ha1 : ∑ x ∈ s, a x = 1 := by simp [ha, hcard.ne']
    have hlin' := hlin s hs a (fun _ _ => (inv_pos.2 hcard).le) ha1
    set z := ∑ x ∈ s, a x • p x with hz
    have hvert : ∀ x ∈ s, x ∈ verts A := fun x hx => ⟨s, hs, hx⟩
    have hzS : z ∈ closedFace (s.biUnion carrier) :=
      (AbstractSimplicialComplex.convex_closedFace _).sum_mem
      (fun _ _ => (inv_pos.2 hcard).le) ha1 fun x hx =>
        closedFace_mono (hsub' hx) (hp x (hvert x hx)).1
    have hzR : z ∈ T'.complex.stdRealization :=
      closedFace_subset_realization _ (hface' s hs hne) hzS
    have hgzS : g.toFun z ∈ closedFace ((s.image e).biUnion carrier) := by
      rw [hlin']
      exact (AbstractSimplicialComplex.convex_closedFace _).sum_mem (fun _ _ =>
        (inv_pos.2 hcard).le) ha1 fun x hx => closedFace_mono (hsub hx) (hp x (hvert x hx)).2
    have hz0 : ∀ w, z w ≠ 0 ↔ w ∈ s.biUnion carrier := fun w => by
      have h0 : ∀ x ∈ s, 0 ≤ a x * p x w := fun x hx =>
        mul_nonneg (inv_pos.2 hcard).le ((hp x (hvert x hx)).1.1.1 w)
      rw [hz, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, ne_eq, Finset.sum_eq_zero_iff_of_nonneg h0,
        Finset.mem_biUnion, not_forall, exists_prop]
      exact exists_congr fun x => and_congr_right fun hx => by
        rw [(hsupp x (hvert x hx)).1 w]
        simp [ha, hcard.ne']
    have hgz0 : ∀ v, g.toFun z v ≠ 0 ↔ v ∈ (s.image e).biUnion carrier := fun v => by
      have h0 : ∀ x ∈ s, 0 ≤ a x * g.toFun (p x) v := fun x hx =>
        mul_nonneg (inv_pos.2 hcard).le ((hp x (hvert x hx)).2.1.1 v)
      rw [hlin', Finset.sum_apply, Finset.image_biUnion]
      simp only [Pi.smul_apply, smul_eq_mul, ne_eq, Finset.sum_eq_zero_iff_of_nonneg h0,
        Finset.mem_biUnion, not_forall, exists_prop]
      exact exists_congr fun x => and_congr_right fun hx => by
        rw [(hsupp x (hvert x hx)).2 v]
        simp [ha, hcard.ne']
    have h' := mem_edgePolygon_iff (ℓ := ℓ') hzS.1
    have h := mem_edgePolygon_iff (ℓ := ℓ) hgzS.1
    simp only [hz0] at h'
    simp only [hgz0] at h
    refine (exists_congr fun l => and_congr_right fun _ => Iff.rfl).trans (h'.symm.trans
      (Iff.trans ?_ h))
    rw [← hg]
    refine ⟨mem_image_of_mem _, fun ⟨y, hy, hyz⟩ => ?_⟩
    rwa [← g.leftInvOn.injOn (hℓ'.edgePolygon_subset hy) hzR hyz]
  · -- the gauge
    have hsingle : ∀ x : verts A, ({x.1} : Finset _) ∈ A := fun ⟨x, s, hs, hxs⟩ =>
      ((PreAbstractSimplicialComplex.isComplex_iff_of_linked hA').1
        (PreAbstractSimplicialComplex.isComplex_image
        (PreAbstractSimplicialComplex.isComplex_baseFaces _) _)).mono hs
        (Finset.singleton_subset_iff.2 hxs)
    have hf : ∀ x : verts A, carrier x.1 ∈ T'.faces ∧ carrier (e x.1) ∈ T.faces := fun x =>
      ⟨by simpa using hface' _ (hsingle x) (Finset.singleton_nonempty _),
        by simpa using hface _ (hsingle x) (Finset.singleton_nonempty _)⟩
    let P : verts A → T'.complex.stdRealization := fun x => ⟨p x.1,
      closedFace_subset_realization _ (hf x).1 (hp _ x.2).1⟩
    have hcP : ∀ x, (cM (P x) : Fin T.numVertices → ℝ) = g.toFun (p x.1) := fun x => hcM _
    obtain ⟨l, hl⟩ := exists_gauge_of_carried hH ψ hψh hψt hd hd'
      (fun x : verts A => φ' x.1) (fun x => φ (e x.1)) P fun x =>
        ⟨_, (hf x).1, _, (hf x).2, hφ'' _, hφ _, (hp _ x.2).1, by rw [hcP]; exact (hp _ x.2).2⟩
    refine ⟨fun x => if hx : x ∈ verts A then l ⟨x, hx⟩ else 0, fun s hs x hx y hy => ?_⟩
    have hxA : x ∈ verts A := ⟨s, hs, hx⟩
    have hyA : y ∈ verts A := ⟨s, hs, hy⟩
    simp only [dif_pos hxA, dif_pos hyA]
    refine hl ⟨x, hxA⟩ ⟨y, hyA⟩ _ (hface' s hs ⟨x, hx⟩) _ (hface s hs ⟨x, hx⟩)
      (hsub' hx (hφ'' x)) (hsub' hy (hφ'' y)) (hsub hx (hφ _)) (hsub hy (hφ _))
      (closedFace_mono (hsub' hx) (hp x hxA).1) (closedFace_mono (hsub' hy) (hp y hyA).1) ?_
    rintro r ⟨a, b, ha, hb, hab, hr⟩
    let q : Label (Fin T'.numVertices) → ℝ := fun v =>
      (if v = x then a else 0) + if v = y then b else 0
    have hq : ∀ {Y : Type} [AddCommMonoid Y] [Module ℝ Y]
        (f : Label (Fin T'.numVertices) → Y), ∑ v ∈ s, q v • f v = a • f x + b • f y := fun f => by
      simp only [q, add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
        hx, hy, if_true]
    have hlr := hlin _ hs q
      (fun v _ => add_nonneg (by split_ifs <;> simp [ha]) (by split_ifs <;> simp [hb]))
      (by simpa [hab] using hq fun _ => (1 : ℝ))
    rw [hq, hq] at hlr
    rw [hcM, ← hr]
    show g.toFun (a • p x + b • p y) ∈ _
    rw [hlr]
    exact AbstractSimplicialComplex.convex_closedFace _ (closedFace_mono (hsub hx) (hp x hxA).2)
      (closedFace_mono (hsub hy) (hp y hyA).2) ha hb hab

end TriangulationB
