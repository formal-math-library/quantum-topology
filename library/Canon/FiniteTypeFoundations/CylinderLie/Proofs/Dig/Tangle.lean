/-
A class which a slot cap of the unit braid turns into the identity is that of a framed tangle.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Dig.IdentityTop
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.Presentation.CircleFree
import Canon.Lemmas.FiniteTypeFoundations.Monoidal.TensorFunctor

/-!
# Digging a tangle out of the cube

A slot cap is presented by a tangle without circles, so its manifold is the cube.  If `R` with a
slot cap of the unit braid under its last pairs is the identity, then filling all bottom tubes of
a tangle presenting `R` gives what the slot cap of all the pairs presents: the manifold is the
cube, and `R` has a surgery presentation without circles.

## Main results

* `FiniteTypeFoundations.CylinderLie.exists_tangle_of_withCap`.
-/

open Set Function TangleB Braid
open Autonomous.WordCat (Slab IsPath)

noncomputable section

namespace FiniteTypeFoundations

variable {g f n : ℕ}

/-- A slot cap is presented without circles. -/
theorem IsSlotCap.exists_isPresentedClass {c : ↥(PureBraidGroup n)} {X : LagrangianClass n 0}
    (hX : IsSlotCap ↑c X) : ∃ S : FramedTangleB (n + 0) 0, IsPresentedClass S X.1 := by
  obtain ⟨v, hv, hX⟩ := hX
  rw [IsPlatClass, ← capWord, platSlabs_zero] at hX
  have hpure : BraidGroup.mk n (FreeGroup.mk v) ∈ PureBraidGroup n := hv ▸ c.2
  let tops : List (ArcIndex n 0 ⊕ Fin 0) := List.ofFn fun j => .inl (.inl j)
  have hlen : tops.length = n := List.length_ofFn
  have htops : (pairEnds tops).map Prod.snd = pairSigns n := by rw [map_snd_pairEnds, hlen]
  have hL2 : (pairEnds tops).length = 2 * n := by
    rw [← List.length_map (as := pairEnds tops) Prod.snd, htops, length_pairSigns]
  obtain ⟨acc, hread, -⟩ := foldl_readSlab_crossingSlabs (capWord v) (pairEnds tops)
    (fun c hc => hL2 ▸ lt_of_mem_capWord hc) [] []
  rw [permuteBy_capWord hpure hL2, htops] at hread
  have hW := isPath_capWord hpure
  obtain ⟨S, hS, D, hD, ⟨hDW, hDb⟩, -⟩ := exists_standardEnds_of_readWord (tops := tops)
    (bots := List.ofFn fun j => .inl (.inr j)) (circs := List.ofFn fun j => .inr j) rfl rfl rfl
    (W := cupSlabs n ++ crossingSlabs (capWord v) (pairSigns n))
    (by rw [htops]; simpa [pairEnds] using hW) (new := tops) (acc := acc) (by simp) (by
      rw [readWord, List.foldl_append]
      have h := foldl_readSlab_cups tops
      rw [hlen] at h
      simp only [List.ofFn_zero, pairEnds, List.flatMap_nil, List.map_nil, h]
      rw [show (tops.flatMap fun a => [a, a]) = (pairEnds tops).map Prod.fst from
        (map_fst_pairEnds tops).symm, hread]
      simp [pairEnds])
  obtain ⟨S', x, hS', hD', hx, -⟩ := hS.exists_presents_isPresentedClass hD
  have h := PresentsWord.of_diagram hS' hD' hx
  have hb : boundarySigns D.bottom = ([] : List Bool) := by rw [hDb]; simp [pairEnds]
  have ht : boundarySigns D.top = pairSigns n :=
    isPath_target_eq D.isPath_slabWord (hb.symm ▸ hDW.symm ▸ hW)
  rw [hb, ht, hDW] at h
  exact ⟨S', h.unique hX ▸ hx⟩

/-- A surgery presentation without circles presents a tangle in the cube. -/
theorem exists_homeomorph_standardCube {S : FramedTangleB (g + f) 0} {B : BottomTopTangle g f}
    (hS : IsSurgeryOn S B) :
    ∃ F : B.carrier ≃ₜ standardCube, ∀ q, (F (B.param q) : Space) = q := by
  obtain ⟨K, J, -, h, ν, hh, -, hcov, -, hparam, -⟩ := hS
  have := B.isTopologicalManifold.t2Space
  have hJ : cubeExterior J = standardCube := by simp [cubeExterior]
  have : CompactSpace (cubeExterior J) := isCompact_iff_compactSpace.1
    (hJ ▸ Metric.isCompact_iff_isClosed_bounded.2
      ⟨isClosed_standardCube, isBounded_standardCube⟩)
  have hsurj : Surjective h := fun y => by
    rcases hcov.symm.subset (mem_univ y) with hy | hy
    · exact hy
    · obtain ⟨j, -⟩ := mem_iUnion.1 hy
      exact j.elim0
  let e : cubeExterior J ≃ₜ B.carrier :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h ⟨hh, hsurj⟩) h.continuous
  have hm : ∀ q : modelSurface 0 0, (q : Space) ∈ standardCube := fun q =>
    (mem_modelSurface_zero.1 q.2).1
  refine ⟨e.symm.trans (Homeomorph.setCongr hJ), fun q => ?_⟩
  have he : e ⟨q, hJ.symm ▸ hm q⟩ = B.param q := hparam _ q rfl
  rw [← he, Homeomorph.trans_apply, e.symm_apply_apply]
  rfl

namespace CylinderLie

/-- **A class capped to the identity is dug out of the cube**: it has a surgery presentation
without circles. -/
theorem exists_tangle_of_withCap {m : ℕ} {R : LagrangianClass g (g + m)}
    {X₁ : LagrangianClass m 0} (hX : IsSlotCap 1 X₁) (hR : withCap R X₁ = idClass g) :
    ∃ S : FramedTangleB (g + (g + m)) 0, IsPresentedClass S R.1 := by
  obtain ⟨Xg, hXg⟩ := exists_isSlotCap (1 : ↥(PureBraidGroup g)) (one_mem _)
  have hb : besideBraid (1 : ↥(PureBraidGroup g)) (1 : ↥(PureBraidGroup m)) = 1 :=
    Subtype.ext (by simp [besideBraid])
  have hXgm : IsSlotCap 1 (LagrangianClass.tensor Xg X₁ : LagrangianClass (g + m) 0) := by
    have h := IsSlotCap.tensor (c := (1 : ↥(PureBraidGroup g))) (d := (1 : ↥(PureBraidGroup m)))
      hXg hX
    rwa [hb] at h
  -- the tensor product of the slot caps factors through the identity over `g` pairs
  have e : CobordismClass.comp R.1 (LagrangianClass.tensor Xg X₁).1 = Xg.1 := by
    have h₁ : LagrangianClass.comp (idClass g) Xg = Xg :=
      Subtype.ext (CobordismClass.identity_comp _)
    have h₂ : LagrangianClass.comp X₁ (idClass 0) = X₁ :=
      Subtype.ext (CobordismClass.comp_identity _)
    have h₃ := LagrangianClass.comp_tensor (idClass g) X₁ Xg (idClass 0)
    rw [h₁, h₂] at h₃
    have h₄ : LagrangianClass.tensor Xg (idClass 0) = Xg := by
      rw [idClass_zero]; exact LagrangianClass.tensor_cube Xg
    rw [h₄] at h₃
    rw [← h₃]
    show CobordismClass.comp R.1 (CobordismClass.comp _ Xg.1) = _
    rw [← CobordismClass.comp_assoc]
    show CobordismClass.comp (withCap R X₁).1 Xg.1 = _
    rw [hR]
    exact CobordismClass.identity_comp _
  obtain ⟨M, hM⟩ := Quot.exists_rep R.1
  obtain ⟨B, hB⟩ := M.exists_presents
  obtain ⟨T, hT⟩ := (Cobordism.identity (g + m)).exists_presents
  have hBc : B.PresentsClass (CobordismClass.comp R.1 (idClass (g + m)).1) :=
    ⟨M, hB, hM.trans (CobordismClass.comp_identity _).symm⟩
  have hTop := hBc.topPart_comp (T := T) ⟨_, hT, rfl⟩
    (presentsClass_topPart_idClass hXgm ⟨_, hT, rfl⟩)
  rw [e] at hTop
  obtain ⟨S₀, B₀, M₀, hS₀, hM₀, e₀⟩ := hXg.exists_isPresentedClass
  obtain ⟨F, hF⟩ := hTop.exists_homeomorph ⟨M₀, hM₀, e₀⟩
  obtain ⟨G, hG⟩ := exists_homeomorph_standardCube hS₀
  obtain ⟨B', -, hpres, S, hS⟩ := B.exists_straightPresentation_zero (F.trans G) fun q => by
    show (G (F (B.topPart.param q)) : Space) = q
    rw [hF]
    exact hG q
  exact ⟨S, B', M, hS.isSurgeryPresentation, hpres M hB, hM⟩

end CylinderLie

end FiniteTypeFoundations

end
