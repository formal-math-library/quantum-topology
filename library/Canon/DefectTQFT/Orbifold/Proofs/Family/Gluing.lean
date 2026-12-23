import Canon.DefectTQFT.Orbifold.Proofs.Family.Ends
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.RealizationSupport

/-!
# Gluing triangulations with full ends

Triangulations with full ends of two bordisms which agree on the common end amalgamate to one of
a gluing of the bordisms, again with full ends, and every fundamental signs on the gluing restrict
to the fundamental signs of the two pieces.

## Main results

* `DefectTQFT.FullEndsTriangulation.exists_gluing`
* `DefectTQFT.FullEndsTriangulation.sign_left`, `DefectTQFT.FullEndsTriangulation.sign_right`
-/

open Function AbstractSimplicialComplex
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FullEndsTriangulation

variable {m : ℕ} {M N P : BordismB.ClosedOrientedManifold m} {W₁ : BordismB M N}
  {W₂ : BordismB N P} {X : BordismB M P} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} {T₀ : TriangulationB M.carrier} {Tm : TriangulationB N.carrier}
  {T₁ : TriangulationB P.carrier}

/-- Points with a common image in the gluing are those with equal coordinates at the middle
vertices and zero coordinates elsewhere. -/
theorem apply_eq_iff (hG : BordismB.IsGluing W₁ W₂ X j₁ j₂)
    (A : FullEndsTriangulation W₁ T₀ Tm) (B : FullEndsTriangulation W₂ Tm T₁)
    (p : A.T.complex.stdRealization) (q : B.T.complex.stdRealization) :
    j₁ (A.T.toHomeomorph p) = j₂ (B.T.toHomeomorph q) ↔
      ∃ z : Fin Tm.numVertices → ℝ, (p : Fin A.T.numVertices → ℝ) = extend A.ι₁ z 0 ∧
        (q : Fin B.T.numVertices → ℝ) = extend B.ι₀ z 0 := by
  classical
  have key : ∀ (y : Tm.complex.stdRealization), ∃ (p' : A.T.complex.stdRealization)
      (q' : B.T.complex.stdRealization),
      (p' : Fin A.T.numVertices → ℝ) = extend A.ι₁ (y : _ → ℝ) 0 ∧
      (q' : Fin B.T.numVertices → ℝ) = extend B.ι₀ (y : _ → ℝ) 0 ∧
      A.T.toHomeomorph p' = W₁.outEnd (Tm.toHomeomorph y) ∧
      B.T.toHomeomorph q' = W₂.inEnd (Tm.toHomeomorph y) := fun y => by
    obtain ⟨p', hp'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization A.strictMono₁.injective
      (fun s hs => (A.mem_iff₁ s).2 hs) y
    obtain ⟨q', hq'⟩ := HQFT.StateSum.exists_extend_mem_stdRealization B.strictMono₀.injective
      (fun s hs => (B.mem_iff₀ s).2 hs) y
    exact ⟨p', q', hp', hq',
      A.apply₁ y p' fun v => (congrFun hp' _).trans (A.strictMono₁.injective.extend_apply _ _ v),
      B.apply₀ y q' fun v => (congrFun hq' _).trans (B.strictMono₀.injective.extend_apply _ _ v)⟩
  constructor
  · intro h
    obtain ⟨n, hn₁, hn₂⟩ := (hG.eq_iff _ _).1 h
    obtain ⟨y, rfl⟩ := Tm.toHomeomorph.surjective n
    obtain ⟨p', q', hp', hq', h₁, h₂⟩ := key y
    obtain rfl : p = p' := A.T.toHomeomorph.injective (hn₁.trans h₁.symm)
    obtain rfl : q = q' := B.T.toHomeomorph.injective (hn₂.trans h₂.symm)
    exact ⟨y, hp', hq'⟩
  · rintro ⟨z, hp, hq⟩
    set S : Finset (Fin Tm.numVertices) := Finset.univ.filter fun u => z u ≠ 0
    have hS₁ : S.image A.ι₁ = Finset.univ.filter fun v => (p : _ → ℝ) v ≠ 0 := by
      ext v
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, hp]
      constructor
      · rintro ⟨u, hu, rfl⟩; rwa [A.strictMono₁.injective.extend_apply]
      · intro hv
        by_cases hv' : ∃ u, A.ι₁ u = v
        · obtain ⟨u, rfl⟩ := hv'
          exact ⟨u, by rwa [A.strictMono₁.injective.extend_apply] at hv, rfl⟩
        · exact absurd (extend_apply' _ _ _ hv') hv
    have hS : S ∈ Tm.faces :=
      (A.mem_iff₁ S).1 (hS₁ ▸ TriangulationB.support_mem_faces p)
    have hz : z ∈ closedFace S := by
      have h := (TriangulationB.comp_mem_closedFace_image A.strictMono₁.injective
        (hS₁.symm ▸ TriangulationB.mem_closedFace_support p)).1
      rwa [hp, show extend A.ι₁ z 0 ∘ A.ι₁ = z from
        funext fun u => A.strictMono₁.injective.extend_apply _ _ u] at h
    obtain ⟨p', q', hp', hq', h₁, h₂⟩ :=
      key ⟨z, closedFace_subset_realization Tm.complex hS hz⟩
    rw [show p = p' from Subtype.ext (hp.trans hp'.symm),
      show q = q' from Subtype.ext (hq.trans hq'.symm), h₁, h₂]
    exact (hG.eq_iff _ _).2 ⟨_, rfl, rfl⟩

/-- Triangulations with full ends which agree on the common end amalgamate to one of the
gluing. -/
theorem exists_gluing (hG : BordismB.IsGluing W₁ W₂ X j₁ j₂)
    (A : FullEndsTriangulation W₁ T₀ Tm) (B : FullEndsTriangulation W₂ Tm T₁) :
    ∃ (C : FullEndsTriangulation X T₀ T₁) (g₁ : Fin A.T.numVertices → Fin C.T.numVertices)
      (g₂ : Fin B.T.numVertices → Fin C.T.numVertices),
      TriangulationB.IsAmalgam C.T j₁ j₂ A.ι₁ B.ι₀ g₁ g₂ ∧ C.ι₀ = g₁ ∘ A.ι₀ ∧
        C.ι₁ = g₂ ∘ B.ι₁ := by
  classical
  obtain ⟨T, g₁, g₂, hA⟩ := TriangulationB.exists_isAmalgam hG.continuous_left hG.continuous_right
    hG.injective_left hG.injective_right
    (fun y => (Set.mem_union _ _ _).1 (hG.range_union.symm ▸ Set.mem_univ y))
    A.ι₁ B.ι₀ A.strictMono₁.injective B.strictMono₀.injective
    (fun u v => A.strictMono₁.lt_iff_lt.trans B.strictMono₀.lt_iff_lt.symm)
    (apply_eq_iff hG A B)
  have hT : T.IsOfClass (𝓡∂ (m + 1)) 1 := hA.isOfClass A.isOfClass B.isOfClass
    (hG.contMDiff_left.of_le (by simp)) hG.injective_mfderiv_left
    (hG.contMDiff_right.of_le (by simp)) hG.injective_mfderiv_right
  -- a vertex of one piece in the image of the other is a middle vertex
  have hl : ∀ a b, g₁ (A.ι₀ a) ≠ g₂ b := fun a b h => by
    obtain ⟨u, hu, -⟩ := hA.inter _ _ h
    exact A.ne a u hu.symm
  have hr : ∀ a b, g₁ a ≠ g₂ (B.ι₁ b) := fun a b h => by
    obtain ⟨u, -, hu⟩ := hA.inter _ _ h
    exact B.ne u b hu
  refine ⟨{
    T := T
    isOfClass := hT
    ι₀ := g₁ ∘ A.ι₀
    ι₁ := g₂ ∘ B.ι₁
    strictMono₀ := hA.strictMono₀.comp A.strictMono₀
    strictMono₁ := hA.strictMono₁.comp B.strictMono₁
    mem_iff₀ := fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    mem_iff₁ := fun s => ⟨fun hs => ?_, fun hs => ?_⟩
    ne := fun a b => hl a _
    notMem := fun a b h => ?_
    apply₀ := fun y y' h => ?_
    apply₁ := fun y y' h => ?_ }, g₁, g₂, hA, rfl, rfl⟩
  · rcases hA.exists_mem _ hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · rw [← Finset.image_image] at h
      exact (A.mem_iff₀ s).1 (Finset.image_injective hA.strictMono₀.injective h ▸ ht)
    · obtain ⟨v, hv⟩ := B.T.nonempty_of_mem t ht
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem g₂ hv)
      exact absurd ha (hl a v)
  · rw [← Finset.image_image]
    exact hA.mem₀ _ ((A.mem_iff₀ s).2 hs)
  · rcases hA.exists_mem _ hs with ⟨t, ht, h⟩ | ⟨t, ht, h⟩
    · obtain ⟨v, hv⟩ := A.T.nonempty_of_mem t ht
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem g₁ hv)
      exact absurd hb.symm (hr v b)
    · rw [← Finset.image_image] at h
      exact (B.mem_iff₁ s).1 (Finset.image_injective hA.strictMono₁.injective h ▸ ht)
  · rw [← Finset.image_image]
    exact hA.mem₁ _ ((B.mem_iff₁ s).2 hs)
  · rcases hA.exists_mem _ h with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · obtain ⟨v, -, hv⟩ := Finset.mem_image.1
        (ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact hr v b hv
    · obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (ht ▸ Finset.mem_insert_self _ _)
      exact hl a v hv.symm
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization A.strictMono₀.injective
      (fun s hs => (A.mem_iff₀ s).2 hs) y
    have hval : ∀ v, (w : _ → ℝ) (A.ι₀ v) = (y : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (A.strictMono₀.injective.extend_apply _ _ v)
    rw [hA.apply₀ w y' (TriangulationB.apply_eq_of_comp_eq hA.strictMono₀.injective
      A.strictMono₀.injective y w y' hval h), A.apply₀ y w hval]
    obtain ⟨ε, hε, he⟩ := hG.exists_inCollar
    exact he _ (by rw [(BordismB.halfLine_coord_eq_zero_iff _).2 rfl]; exact hε)
  · obtain ⟨w, hw⟩ := HQFT.StateSum.exists_extend_mem_stdRealization B.strictMono₁.injective
      (fun s hs => (B.mem_iff₁ s).2 hs) y
    have hval : ∀ v, (w : _ → ℝ) (B.ι₁ v) = (y : _ → ℝ) v := fun v =>
      (congrFun hw _).trans (B.strictMono₁.injective.extend_apply _ _ v)
    rw [hA.apply₁ w y' (TriangulationB.apply_eq_of_comp_eq hA.strictMono₁.injective
      B.strictMono₁.injective y w y' hval h), B.apply₁ y w hval]
    obtain ⟨ε, hε, he⟩ := hG.exists_outCollar
    exact he _ (by rw [(BordismB.halfLine_coord_eq_zero_iff _).2 rfl]; exact hε)

variable {A : FullEndsTriangulation W₁ T₀ Tm} {B : FullEndsTriangulation W₂ Tm T₁}
  {T : TriangulationB X.carrier} {g₁ : Fin A.T.numVertices → Fin T.numVertices}
  {g₂ : Fin B.T.numVertices → Fin T.numVertices}

/-- Fundamental signs of the gluing restrict to those of the first piece. -/
theorem sign_left (hG : BordismB.IsGluing W₁ W₂ X j₁ j₂) (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    (hA : TriangulationB.IsAmalgam T j₁ j₂ A.ι₁ B.ι₀ g₁ g₂)
    {ε : A.T.Simplex (m + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle W₁.orientation (A.T.signedChain ε))
    {ε' : T.Simplex (m + 1) → ℤˣ}
    (hε' : Manifold.IsFundamentalCycle X.orientation (T.signedChain ε'))
    {s : A.T.Simplex (m + 1)} {s' : T.Simplex (m + 1)} (h : s'.1 = s.1.image g₁) :
    ε' s' = ε s :=
  A.isOfClass.sign_eq_of_injective hT hε hε' (hG.contMDiff_left.of_le (by simp))
    hG.injective_left (fun x hx => hG.preservesAt_left x fun hx' =>
      (𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x |>.1 hx
        (show x ∈ (𝓡∂ (m + 1)).boundary _ from W₁.boundary_eq ▸ Or.inr hx'))
    (TriangulationB.toSingular_eq_comp hA.strictMono₀ hA.apply₀ s s' h)

/-- Fundamental signs of the gluing restrict to those of the second piece. -/
theorem sign_right (hG : BordismB.IsGluing W₁ W₂ X j₁ j₂) (hT : T.IsOfClass (𝓡∂ (m + 1)) 1)
    (hA : TriangulationB.IsAmalgam T j₁ j₂ A.ι₁ B.ι₀ g₁ g₂)
    {ε : B.T.Simplex (m + 1) → ℤˣ}
    (hε : Manifold.IsFundamentalCycle W₂.orientation (B.T.signedChain ε))
    {ε' : T.Simplex (m + 1) → ℤˣ}
    (hε' : Manifold.IsFundamentalCycle X.orientation (T.signedChain ε'))
    {s : B.T.Simplex (m + 1)} {s' : T.Simplex (m + 1)} (h : s'.1 = s.1.image g₂) :
    ε' s' = ε s :=
  B.isOfClass.sign_eq_of_injective hT hε hε' (hG.contMDiff_right.of_le (by simp))
    hG.injective_right (fun x hx => hG.preservesAt_right x fun hx' =>
      (𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint x |>.1 hx
        (show x ∈ (𝓡∂ (m + 1)).boundary _ from W₂.boundary_eq ▸ Or.inl hx'))
    (TriangulationB.toSingular_eq_comp hA.strictMono₁ hA.apply₁ s s' h)

end DefectTQFT.FullEndsTriangulation
