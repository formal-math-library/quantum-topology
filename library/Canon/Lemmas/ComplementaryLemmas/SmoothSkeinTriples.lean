/-
Smooth skein triples are Kauffman skein related.
-/
import Canon.Lemmas.SharedLemmasB.SkeinCrossing
import Canon.Lemmas.SharedLemmasB.SkeinPictures.Triples

/-!
# Smooth skein triples are Kauffman skein related

A skein triple of smooth framed links (`Skein.IsSkeinTriple`) consists of smoothly embedded annuli,
which inside a smoothly embedded ball are the standard pictures.  The relation
`KauffmanSkein.IsSkeinRelated` compares topological framed links in a topological ball, and asks
that the strands of the pictures run lengthwise along the annuli.  Three topological framed links
with the annuli of a smooth skein triple satisfy it.

## Main results

* `ComplementaryLemmas.exists_framedLink_of_tubes`: framed links given by tubes as framed links.
* `ComplementaryLemmas.isSkeinRelated_of_isSkeinTriple`: the skein triples; in space,
  `ComplementaryLemmas.isSkeinRelated_space`.
-/

open Set Topology unitInterval
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

section Tubes

variable {M : Type*} [TopologicalSpace M]

/-- Every point of the cube is a triple of coordinates. -/
theorem surjective_ofStandardBall : Function.Surjective SkeinCube.ofStandardBall := fun p =>
  ⟨(⟨p.1.1, p.2.1.1, p.2.2.1⟩, ⟨p.1.2.1, p.2.1.2.1, p.2.2.2.1⟩, ⟨p.1.2.2, p.2.1.2.2, p.2.2.2.2⟩),
    rfl⟩

/-- A framed link given by tubes in a Hausdorff space is a framed link with the same annuli; its
strands in a chart of the cube run lengthwise along the annuli for the one as for the other. -/
theorem exists_framedLink_of_tubes [T2Space M] (T : FramedLink M) :
    ∃ K : Canon.Skein.FramedLink M ∅, K.ribbon = T.ribbon ∧
      ∀ (β : C(SkeinCube, M)) (S₁ E₁ E₁' S₂ E₂ E₂' : Set SkeinCube),
        Kauffman.FibreClause T.ribbonMap T.bands β S₁ E₁ E₁' S₂ E₂ E₂' →
          K.FibreClause (β.comp SkeinCube.ofStandardBall) (SkeinCube.ofStandardBall ⁻¹' S₁)
            (SkeinCube.ofStandardBall ⁻¹' E₁) (SkeinCube.ofStandardBall ⁻¹' E₁')
            (SkeinCube.ofStandardBall ⁻¹' S₂) (SkeinCube.ofStandardBall ⁻¹' E₂)
            (SkeinCube.ofStandardBall ⁻¹' E₂') := by
  let e := Fintype.equivFin T.ι
  have hb : Continuous FramedLink.band := Continuous.subtype_mk (by fun_prop) _
  have hbi : Function.Injective FramedLink.band := fun s s' h => by
    have h' := congrArg Subtype.val h
    simp only [FramedLink.band] at h'
    exact Subtype.ext (by linarith)
  have hu : ∀ u : Canon.Skein.TrackInterval, (1 + (u : ℝ)) / 2 ∈ I := fun u =>
    ⟨by linarith [u.2.1], by linarith [u.2.2]⟩
  let G : C(Fin (Fintype.card T.ι) × Circle × I × Canon.Skein.TrackInterval, M) :=
    ⟨fun x => T.toFun (e.symm x.1) (x.2.1, FramedLink.band x.2.2.1, ⟨(1 + (x.2.2.2 : ℝ)) / 2,
      hu _⟩), continuous_prod_of_discrete_left.2 fun i => (T.toFun (e.symm i)).continuous.comp
        (by fun_prop)⟩
  have hG : IsEmbedding G := by
    refine (G.continuous.isClosedEmbedding fun x y h => ?_).isEmbedding
    obtain ⟨h1, h2⟩ := Prod.mk.inj (@T.injective (e.symm x.1, _) (e.symm y.1, _) h)
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    obtain ⟨h3, h4⟩ := Prod.mk.inj h3
    refine Prod.ext (e.symm.injective h1) (Prod.ext h2 (Prod.ext (hbi h3) (Subtype.ext ?_)))
    have h5 := congrArg Subtype.val h4
    dsimp only at h5
    linarith
  have h0 : IsEmbedding fun x : Fin (Fintype.card T.ι) × Circle × I =>
      (x.1, x.2.1, x.2.2, (⟨0, by norm_num⟩ : Canon.Skein.TrackInterval)) :=
    Function.LeftInverse.isEmbedding (f := fun y => (y.1, y.2.1, y.2.2.1)) (fun _ => rfl)
      (by fun_prop) (by fun_prop)
  let K : Canon.Skein.FramedLink M ∅ :=
    { n := Fintype.card T.ι
      toFun := G.comp ⟨_, h0.continuous⟩
      isEmbedding := hG.comp h0
      notMem := fun _ h => h
      tame := ⟨G, hG, fun x u hu => by
        obtain rfl : u = ⟨0, by norm_num⟩ := Subtype.ext hu
        rfl⟩ }
  let f : Fin (Fintype.card T.ι) × Circle × I ≃ T.ι × Circle × I := e.symm.prodCongr (Equiv.refl _)
  have hf : ∀ x, K.toFun x = T.ribbonMap (f x) := fun x => by
    refine congrArg (fun u : I => T.toFun (e.symm x.1) (x.2.1, FramedLink.band x.2.2, u))
      (Subtype.ext ?_)
    show (1 + (0 : ℝ)) / 2 = 1 / 2
    rw [add_zero]
  have himg : ∀ B, K.toFun '' (f ⁻¹' B) = T.ribbonMap '' B := fun B => by
    rw [funext hf, ← image_image T.ribbonMap, f.image_preimage]
  have hβ : ∀ (β : C(SkeinCube, M)) (S : Set SkeinCube),
      β.comp SkeinCube.ofStandardBall '' (SkeinCube.ofStandardBall ⁻¹' S) = β '' S := fun β S => by
    rw [ContinuousMap.coe_comp, image_comp, surjective_ofStandardBall.image_preimage]
  have hband : ∀ k a ℓ, Canon.Skein.arcBand (e k) a ℓ = f ⁻¹' T.arcBand k a ℓ := fun k a ℓ => by
    ext x
    exact and_congr_left' e.symm_apply_eq.symm
  have hfibre : ∀ k a, Canon.Skein.arcFibre (e k) a = f ⁻¹' T.arcFibre k a := fun k a => by
    ext x
    exact and_congr_left' e.symm_apply_eq.symm
  refine ⟨K, ?_, fun β S₁ E₁ E₁' S₂ E₂ E₂' h => ?_⟩
  · rw [SharedLemmasB.ribbon_eq_range, Canon.Skein.FramedLink.ribbon, funext hf]
    exact f.surjective.range_comp T.ribbonMap
  · obtain ⟨-, ⟨k₁, a₁, ℓ₁, h1, h2, rfl⟩, -, ⟨k₂, a₂, ℓ₂, h3, h4, rfl⟩, h5, h6, h7, h8⟩ := h
    refine ⟨e k₁, e k₂, a₁, ℓ₁, a₂, ℓ₂, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
    · rw [hband, hband]
      exact h5.preimage _
    · rw [hband, hband, ← preimage_union, ← h6, ← preimage_comp, funext hf]
      exact congrArg _ (surjective_ofStandardBall.range_comp β)
    · rw [Canon.Skein.FramedLink.BandOnto]
      simp only [hband, hfibre, himg, hβ]
      exact h7
    · rw [Canon.Skein.FramedLink.BandOnto]
      simp only [hband, hfibre, himg, hβ]
      exact h8

end Tubes

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ M]

open KauffmanSkein.IsSkeinRelated Canon.Skein.HonestPort in
/-- **Smooth skein triples are Kauffman skein related.**  Let `M` be an oriented 3-manifold whose
charts have positive coordinates.  Three framed links with the annuli of a skein triple of smooth
framed links are Kauffman skein related. -/
theorem isSkeinRelated_of_isSkeinTriple [HasGroupoid M orientedGroupoid]
    {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) M}
    (ho : ∀ x : M, o.PreservesAt (Manifold.Orientation.euclidean 3)
      (SharedLemmasB.SkeinPictures.coords ∘ chartAt (ℝ × ℝ × ℝ) x) x)
    {Lp L0 Li : Skein.FramedLink 𝓘(ℝ, ℝ × ℝ × ℝ) M} (h : Skein.IsSkeinTriple o Lp L0 Li)
    {K K₀ Ki : Canon.Skein.FramedLink M ∅} (hK : K.ribbon = Lp) (hK₀ : K₀.ribbon = L0)
    (hKi : Ki.ribbon = Li) : KauffmanSkein.IsSkeinRelated K K₀ Ki := by
  have := Lp.t2Space
  have hE : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := Fact.out
  obtain ⟨φ, hφ, hinj, β, hβ, T, T₀, Ti, h1, h2, h3, h4, h5, hR, hR₀, hRi, hf, hf₀, hfi⟩ :=
    SharedLemmasB.exists_isFibredTriple hE h
  -- the moved links, as topological framed links
  have hiso : ∀ {L : Skein.FramedLink 𝓘(ℝ, ℝ × ℝ × ℝ) M} {K K' : Canon.Skein.FramedLink M ∅}
      {T : FramedLink M}, (∀ S : FramedLink M, S.ribbon = L → S.Isotopic T) → K.ribbon = L →
      K'.ribbon = T.ribbon → K'.Isotopic K := fun {L K K' T} hT hK hK' => by
    obtain ⟨S, hS⟩ := SharedLemmasB.exists_framedLink_ribbon_eq o hE L
    obtain ⟨ψ, ⟨H⟩, hψ⟩ := hT S hS
    exact SharedLemmasB.SkeinPictures.ambientIsotopic_symm
      ⟨ψ, ⟨⟨H.toHomotopy, fun t => ⟨H.prop' t, fun x hx => hx.elim⟩⟩⟩, by
        rw [hK, ← hS, hψ, hK']⟩
  obtain ⟨L, hL, hLf⟩ := exists_framedLink_of_tubes T
  obtain ⟨L₀, hL₀, hLf₀⟩ := exists_framedLink_of_tubes T₀
  obtain ⟨Li', hLi, hLfi⟩ := exists_framedLink_of_tubes Ti
  have hr : (φ ∘ SharedLemmasB.SkeinPictures.cubeChart) '' Icc (-1) 1 = range β := by
    rw [funext hβ]
    exact (image_eq_range _ _)
  -- the pictures, as subsets of space
  have hp : ∀ {A : Set M} {S : Set SkeinCube} {R : Set (ℝ × ℝ × ℝ)}, β ⁻¹' A = S →
      R ⊆ Icc (-1) 1 → (∀ p : SkeinCube, p ∈ S ↔ p.1 ∈ R) →
      Icc (-1) 1 ∩ (φ ∘ SharedLemmasB.SkeinPictures.cubeChart) ⁻¹' A = R := fun {A S R} hA hR hS => by
    ext p
    refine ⟨fun hp => (hS ⟨p, hp.1⟩).1 (hA.le ?_), fun hp => ⟨hR hp, ?_⟩⟩
    · rw [mem_preimage, hβ]
      exact hp.2
    · have h := hA.ge ((hS ⟨p, hR hp⟩).2 hp)
      rwa [mem_preimage, hβ] at h
  have hx : ∀ q : SkeinCube, |q.1.1| ≤ 1 := fun q => abs_le.2 ⟨q.2.1.1, q.2.2.1⟩
  refine ⟨L, L₀, Li', hiso h1 hK hL, hiso h2 hK₀ hL₀, hiso h3 hKi hLi,
    φ ∘ SharedLemmasB.SkeinPictures.cubeChart,
    SharedLemmasB.SkeinPictures.isOrientedBall_comp_cubeChart ho hφ, ?_, ?_, ?_, ?_, ?_,
    β.comp SkeinCube.ofStandardBall, fun p => hβ _, hLf _ _ _ _ _ _ _ hf, hLf₀ _ _ _ _ _ _ _ hf₀,
    hLfi _ _ _ _ _ _ _ hfi⟩
  · rw [hr, hL, hL₀, h4]
  · rw [hr, hL, hLi, h5]
  · rw [hL]
    exact hp hR (fun p hp => (cube_inter_ribbon_LxFull.ge hp).1)
      fun q => ⟨fun h => ⟨hx q, h⟩, fun h => h.2⟩
  · rw [hL₀]
    exact hp hR₀ (fun p hp => (cube_inter_ribbon_La.ge hp).1)
      fun q => ⟨fun h => ⟨h.1, h.2.1, hx q, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩
  · rw [hLi]
    exact hp hRi (fun p hp => (cube_inter_ribbon_Lb.ge hp).1)
      fun q => ⟨fun h => ⟨h.1, hx q, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- In space, with the orientation that the coordinates preserve, framed links with the annuli of a
skein triple of smooth framed links are Kauffman skein related. -/
theorem isSkeinRelated_space {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)}
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) SharedLemmasB.SkeinPictures.coords)
    {Lp L0 Li : Skein.FramedLink 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} (h : Skein.IsSkeinTriple o Lp L0 Li)
    {K K₀ Ki : Canon.Skein.FramedLink (ℝ × ℝ × ℝ) ∅} (hK : K.ribbon = Lp) (hK₀ : K₀.ribbon = L0)
    (hKi : Ki.ribbon = Li) : KauffmanSkein.IsSkeinRelated K K₀ Ki :=
  isSkeinRelated_of_isSkeinTriple (fun x => by
    rw [chartAt_self_eq]
    exact ho x) h hK hK₀ hKi

end ComplementaryLemmas
