/-
Smooth diagrams of knots.
-/
import Canon.Bridge.Proofs.Heegaard.KnotExistence
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.FlowDiagram
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram

/-!
# Smooth diagrams of knots

A diagram read off from a flow which carries a knot gives a smooth diagram with one basepoint
of each kind which is compatible with the knot.

## Main results

* `FloerAnalysis.Diag.exists_isSmoothDiagram_isKnotDiagram_of_middleSurface`,
  `exists_isSmoothDiagram_isKnotDiagram`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.Diag

open Canon Canon.Floer.Heegaard Canon.HeegaardFlow

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- A set is preconnected if each of its components holds the only point of a family. -/
private theorem isPreconnected_of_existsUnique {X ι : Type*} [TopologicalSpace X]
    [Subsingleton ι] {A : Set X} {b : ι → X}
    (hA : ∀ y ∈ A, ∃! i, b i ∈ connectedComponentIn A y) : IsPreconnected A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isPreconnected_empty
  obtain ⟨i, hi, -⟩ := hA x hx
  refine (show A = connectedComponentIn A x from Subset.antisymm (fun y hy => ?_)
    (connectedComponentIn_subset A x)) ▸ isPreconnected_connectedComponentIn
  obtain ⟨j, hj, -⟩ := hA y hy
  rw [← Subsingleton.elim j i] at hi
  exact connectedComponentIn_eq hi ▸ connectedComponentIn_eq hj ▸ mem_connectedComponentIn hy

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A smooth diagram with `k = 1` basepoints is one with one basepoint. -/
private theorem exists_one {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
    {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {oX : Manifold.Orientation (𝓡 2) X}
    {C : X × ℝ → M} {H₁ H₂ : Set M} {a b : Fin (g + k - 1) → Circle → X} {w : Fin k → X}
    {A B : Fin (g + k - 1) → Set X} (h : IsSmoothDiagram o g k oX C H₁ H₂ a b w) (hk : k = 1)
    (hA : ∀ j, range (a j) = A j) (hB : ∀ j, range (b j) = B j) (i : Fin k) :
    ∃ a' b' : Fin (g + 1 - 1) → Circle → X,
      IsSmoothDiagram o g 1 oX C H₁ H₂ a' b' ![w i] ∧
        (∀ j, range (a' j) = A (Fin.cast (by rw [hk]) j)) ∧
        ∀ j, range (b' j) = B (Fin.cast (by rw [hk]) j) := by
  subst hk
  exact ⟨a, b, by rwa [show (![w i] : Fin 1 → X) = w from funext fun j => by
    fin_cases j; exact congrArg w (Subsingleton.elim _ _)], hA, hB⟩

/-- A middle surface of a flow which carries a knot, with a system on a surface which goes to its
cores and to the two feet of the knot, gives a smooth diagram compatible with the knot on the
collar along the flow; its circles are those of the system. -/
theorem exists_isSmoothDiagram_isKnotDiagram_of_middleSurface (o : Manifold.Orientation (𝓡 3) M)
    {N : ClosedOrientedManifold 3} (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K : Knot.Link (𝓡 3) M 1)
    {K' : Circle → N.carrier} (hK : ∀ θ, K 0 θ = Φ (K' (Circle.exp θ)))
    (P : PointedHeegaardDiagram) (z : Fin P.numBasepoints → P.surface)
    (hk : P.numBasepoints = 1) (hz : ∀ i, z i ∈ P.curves.complement)
    {H : HeegaardFlow N} (m : H.MiddleSurface) (hc : H.toLinearZeroFlow.CarriesKnot K')
    (φ : P.surface ≃ₘ⟮𝓡 2, 𝓡 2⟯ m.surface.carrier)
    (eα : Fin (P.genus + P.numBasepoints - 1) ≃ H.zeros 1)
    (eβ : Fin (P.genus + P.numBasepoints - 1) ≃ H.reverse.zeros 1)
    (hα : ∀ i, φ '' P.curves.alpha i = m.comingFrom (eα i).1)
    (hβ : ∀ i, φ '' P.curves.beta i = m.reverse.comingFrom (eβ i).1)
    (i₀ : Fin P.numBasepoints) (hw : φ (P.curves.base i₀) = m.upperFoot K')
    (hz' : φ (z i₀) = m.lowerFoot K') :
    ∃ (oX : Manifold.Orientation (𝓡 2) P.surface)
      (a b : Fin (P.genus + 1 - 1) → Circle → P.surface),
      IsSmoothDiagram o P.genus 1 oX (flowCollar Φ m P φ) (Φ '' m.sideBelow 0)
        (Φ '' m.reverse.sideBelow 0) a b ![P.curves.base i₀] ∧
      IsSmoothDiagram o P.genus 1 oX (flowCollar Φ m P φ) (Φ '' m.sideBelow 0)
        (Φ '' m.reverse.sideBelow 0) a b ![z i₀] ∧
      Manifold3.IsKnotDiagram P.genus 1 (Φ '' m.sideBelow 0) (Φ '' m.reverse.sideBelow 0)
        (fun i => level (flowCollar Φ m P φ) ∘ a i) (fun j => level (flowCollar Φ m P φ) ∘ b j)
        (level (flowCollar Φ m P φ) ∘ ![P.curves.base i₀])
        (level (flowCollar Φ m P φ) ∘ ![z i₀]) K ∧
      (∀ i, range (a i) = P.curves.alpha (Fin.cast (by rw [hk]) i)) ∧
      ∀ j, range (b j) = P.curves.beta (Fin.cast (by rw [hk]) j) := by
  have hsub : Subsingleton (Fin P.numBasepoints) := hk ▸ inferInstance
  have := m.connectedSpace
  have : ConnectedSpace P.surface :=
    φ.toHomeomorph.symm.surjective.connectedSpace φ.toHomeomorph.symm.continuous
  obtain ⟨oX, a₀, b₀, h₀, har, hbr⟩ :=
    exists_isSmoothDiagram_of_middleSurface o Φ m P φ eα eβ hα hβ
  obtain ⟨a, b, h, ha, hb⟩ := exists_one h₀ hk har hbr i₀
  have hidx : P.genus + 1 - 1 = P.genus + P.numBasepoints - 1 := by rw [hk]
  set C := flowCollar Φ m P φ with hC
  have hι : IsEmbedding (level C) := h.isEmbedding_level
  have hA : Manifold3.circleSet (fun i => level C ∘ a i) = level C '' P.curves.alphaUnion := by
    simp only [Manifold3.circleSet, range_comp, ← image_iUnion, ha, CurveSystem.alphaUnion,
      (finCongr hidx).surjective.iUnion_comp P.curves.alpha, ← finCongr_apply]
  have hB : Manifold3.circleSet (fun j => level C ∘ b j) = level C '' P.curves.betaUnion := by
    simp only [Manifold3.circleSet, range_comp, ← image_iUnion, hb, CurveSystem.betaUnion,
      (finCongr hidx).surjective.iUnion_comp P.curves.beta, ← finCongr_apply]
  have hbase : ∀ {x}, x ∈ P.curves.complement → level C x ∈
      (Φ '' m.sideBelow 0 ∩ Φ '' m.reverse.sideBelow 0) \
        (Manifold3.circleSet (fun i => level C ∘ a i) ∪
          Manifold3.circleSet fun j => level C ∘ b j) := fun {x} hx => by
    rw [hA, hB, ← h.range_eq, ← image_union]
    exact ⟨mem_range_self x, fun e => hx (hι.injective.mem_set_image.1 e)⟩
  -- the two arcs of the knot
  have hcon : IsPreconnected P.curves.alphaUnionᶜ ∧ IsPreconnected P.curves.betaUnionᶜ :=
    ⟨isPreconnected_of_existsUnique P.existsUnique_base_alpha,
      isPreconnected_of_existsUnique P.existsUnique_base_beta⟩
  have hwA : φ (P.curves.base i₀) ∈ φ '' P.curves.alphaUnionᶜ :=
    mem_image_of_mem φ fun e => P.base_mem_complement i₀ (Or.inl e)
  have hwB : φ (P.curves.base i₀) ∈ φ '' P.curves.betaUnionᶜ :=
    mem_image_of_mem φ fun e => P.base_mem_complement i₀ (Or.inr e)
  have hzA : φ (z i₀) ∈ φ '' P.curves.alphaUnionᶜ :=
    mem_image_of_mem φ fun e => hz i₀ (Or.inl e)
  have hzB : φ (z i₀) ∈ φ '' P.curves.betaUnionᶜ :=
    mem_image_of_mem φ fun e => hz i₀ (Or.inr e)
  rw [hw] at hwA hwB
  rw [hz'] at hzA hzB
  have hne : m.lowerFoot K' ≠ m.upperFoot K' := (m.upperFoot_ne_lowerFoot hc).symm
  have hmid : m.sideBelow 0 ∩ m.reverse.sideBelow 0 = m.collar '' (univ ×ˢ {0}) := by
    simpa using m.sideBelow_inter_reverse 0
  have e0 : ∀ y, m.reverse.collar (y, 0) = m.collar (y, 0) := fun y =>
    (m.reverse_collar y 0).trans (by rw [neg_zero])
  have hmid' : m.reverse.sideBelow 0 ∩ m.sideBelow 0 = m.reverse.collar '' (univ ×ˢ {0}) := by
    rw [inter_comm, hmid]
    simp only [prod_singleton, image_image]
    exact image_congr' fun y => (e0 y).symm
  obtain ⟨s, t, hs, ht, hKs, hKt, hlow, hupp⟩ := m.exists_angles_of_carriesKnot hc
  have hfeet : {y | m.collar (y, 0) ∈ range K'} = {m.lowerFoot K', m.upperFoot K'} := by
    ext y
    exact (m.collar_mem_range_iff hc y 0).trans or_comm
  have hkA : K 0 '' Icc s t = Φ '' insert H.source
      (m.collar '' (({m.lowerFoot K', m.upperFoot K'} : Set m.surface.carrier) ×ˢ Iic 0)) := by
    rw [image_congr' hK, ← image_image Φ, hlow, m.range_inter_sideBelow hc, hfeet]
  have hkB : K 0 '' Icc t (s + 2 * π) = Φ '' insert H.reverse.source (m.reverse.collar ''
      (({m.upperFoot K', m.lowerFoot K'} : Set m.surface.carrier) ×ˢ Iic 0)) := by
    rw [image_congr' hK, ← image_image Φ, hupp, ← neg_surjective.range_comp K']
    refine congrArg (image Φ) ((m.reverse.range_inter_sideBelow hc.reverse).trans ?_)
    refine congrArg (fun S => insert H.reverse.source (m.reverse.collar '' (S ×ˢ Iic 0))) ?_
    ext y
    show m.reverse.collar (y, 0) ∈ range (fun u => K' (-u)) ↔ _
    rw [show range (fun u => K' (-u)) = range K' from neg_surjective.range_comp K', e0]
    exact m.collar_mem_range_iff hc y 0
  have hφb : Bijective φ := φ.toEquiv.bijective
  have h₁ : Manifold3.IsPushedArc (Φ '' m.sideBelow 0) (Φ '' m.reverse.sideBelow 0)
      (Manifold3.circleSet fun i => level C ∘ a i) (level C (z i₀))
      (level C (P.curves.base i₀)) (K 0 '' Icc s t) := by
    have harc := (Bridge.exists_isPushedArc_middleSurface m
      (φ.toHomeomorph.isOpenMap _ (isCompact_iUnion P.isCompact_alpha).isClosed.isOpen_compl)
      (hcon.1.image _ φ.continuous.continuousOn) (by
        rintro _ ⟨x, hx, rfl⟩ q hq hy
        obtain ⟨i, hi⟩ := eα.surjective ⟨q, hq⟩
        rw [show q = (eα i).1 from (congrArg Subtype.val hi).symm, ← hα] at hy
        exact hx (mem_iUnion.2 ⟨i, φ.injective.mem_set_image.1 hy⟩))
      hzA hwA hne hmid).image Φ.toHomeomorph
    simp only [Diffeomorph.coe_toHomeomorph] at harc
    rw [image_compl_eq hφb, compl_compl, ← hkA,
      image_image, image_image] at harc
    rw [hA]
    simpa only [level, hC, flowCollar, hw, hz', CurveSystem.alphaUnion] using harc
  have h₂ : Manifold3.IsPushedArc (Φ '' m.reverse.sideBelow 0) (Φ '' m.sideBelow 0)
      (Manifold3.circleSet fun j => level C ∘ b j) (level C (P.curves.base i₀))
      (level C (z i₀)) (K 0 '' Icc t (s + 2 * π)) := by
    have harc := (Bridge.exists_isPushedArc_middleSurface m.reverse
      (φ.toHomeomorph.isOpenMap _ (isCompact_iUnion P.isCompact_beta).isClosed.isOpen_compl)
      (hcon.2.image _ φ.continuous.continuousOn) (by
        rintro _ ⟨x, hx, rfl⟩ q hq hy
        obtain ⟨i, hi⟩ := eβ.surjective ⟨q, hq⟩
        rw [show q = (eβ i).1 from (congrArg Subtype.val hi).symm, ← hβ] at hy
        exact hx (mem_iUnion.2 ⟨i, φ.injective.mem_set_image.1 hy⟩))
      hwB hzB hne.symm hmid').image Φ.toHomeomorph
    simp only [Diffeomorph.coe_toHomeomorph] at harc
    rw [hB]
    convert harc using 1
    · rw [image_compl_eq hφb]
      erw [compl_compl, image_image, image_image]
      exact image_congr' fun x => congrArg Φ (e0 (φ x)).symm
    · exact congrArg Φ ((congrArg (fun y => m.collar (y, 0)) hw).trans (e0 _).symm)
    · exact congrArg Φ ((congrArg (fun y => m.collar (y, 0)) hz').trans (e0 _).symm)
    · exact hkB
  have hwz : level C (P.curves.base i₀) ≠ level C (z i₀) := hι.injective.ne fun e =>
    hne (hz'.symm.trans ((congrArg φ e).symm.trans hw))
  have hone : ∀ x : P.surface, level C ∘ ![x] = ![level C x] := fun x =>
    funext fun j => by fin_cases j; rfl
  have hd := Manifold3.isKnotDiagram_one_of_isPushedArc h.isPointed.isHeegaardDiagram
    h.isPointed.transverse (hbase (P.base_mem_complement i₀)) (hbase (hz i₀)) hwz
    (hs.2.trans ht.1) (by linarith [hs.1, ht.2]) (by rw [hK, hKs]; simp [hC, hz'])
    (by rw [hK, hKt]; simp [hC, hw]) h₁ h₂
  rw [← hone, ← hone] at hd
  exact ⟨oX, a, b, h, { h with isPointed := hd.isPointed.2 }, hd, ha, hb⟩

/-- A diagram read off from a flow which carries a knot gives a smooth diagram, compatible with
the knot, of every manifold diffeomorphic to that of the flow; its circles are those of the
diagram. -/
theorem exists_isSmoothDiagram_isKnotDiagram (o : Manifold.Orientation (𝓡 3) M)
    {N : ClosedOrientedManifold 3} (Φ : N.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (K : Knot.Link (𝓡 3) M 1)
    {K' : Circle → N.carrier} (hK : ∀ θ, K 0 θ = Φ (K' (Circle.exp θ)))
    (P : PointedHeegaardDiagram) (z : Fin P.numBasepoints → P.surface)
    (hk : P.numBasepoints = 1) (hz : ∀ i, z i ∈ P.curves.complement)
    (hr : ∀ i, IsReadFromKnotFlow P.orientation N K' P.curves.alpha P.curves.beta
      (P.curves.base i) (z i)) (i₀ : Fin P.numBasepoints) :
    ∃ (oX : Manifold.Orientation (𝓡 2) P.surface) (C : P.surface × ℝ → M) (H₁ H₂ : Set M)
      (a b : Fin (P.genus + 1 - 1) → Circle → P.surface),
      IsSmoothDiagram o P.genus 1 oX C H₁ H₂ a b ![P.curves.base i₀] ∧
      IsSmoothDiagram o P.genus 1 oX C H₁ H₂ a b ![z i₀] ∧
      Manifold3.IsKnotDiagram P.genus 1 H₁ H₂ (fun i => level C ∘ a i) (fun j => level C ∘ b j)
        (level C ∘ ![P.curves.base i₀]) (level C ∘ ![z i₀]) K ∧
      (∀ i, range (a i) = P.curves.alpha (Fin.cast (by rw [hk]) i)) ∧
      ∀ j, range (b j) = P.curves.beta (Fin.cast (by rw [hk]) j) := by
  obtain ⟨H, m, φ, eα, eβ, hc, -, hα, hβ, hw, hz'⟩ :=
    PointedHeegaardDiagram.exists_middleSurface_of_isReadFromKnotFlow (hr i₀)
  obtain ⟨oX, a, b, h⟩ := exists_isSmoothDiagram_isKnotDiagram_of_middleSurface o Φ K hK P z hk hz
    m hc φ eα eβ hα hβ i₀ hw hz'
  exact ⟨oX, _, _, _, a, b, h⟩

end FloerAnalysis.Diag

end
