/-
Changes of the surface generators of a marking by automorphisms fixing the surface word.
-/
import Canon.Bridge.Proofs.Casson.Heegaard.MarkingExists
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.MarkingUnique

/-!
# Changes of marked generators

Two markings of one splitting differ, along a path, by an automorphism of the free group fixing
the surface word; the argument is that of `Canon.CassonHeegaard.intersectionNumber_eq_of_markings`
stopped before the intersection numbers are compared. Such an automorphism keeps standard
generators and bases with the sense of a boundary.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_relatorAutomorphism_of_markings`
* `FarTopology.InstantonClosed.Casson.hasBoundaryBasis_change`
* `FarTopology.InstantonClosed.Casson.exists_leftWord_change`, `exists_rightWord_change`
-/

noncomputable section

open Set Topology Canon Canon.CassonHeegaard
open scoped Manifold ContDiff unitInterval
open FundamentalGroup (fundamentalGroupMulEquivOfPath fromPath)
open Canon.SurfaceWord (orientableWord)

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {U V : Set M}

/-- The generators of a marking, as one family. -/
def markingGen {o : ManifoldOrientation (𝓡 3) M} (m : HeegaardMarking o g U V)
    (j : Fin g × Fin 2) : FundamentalGroup ↥(U ∩ V) m.base :=
  ![m.a j.1, m.b j.1] j.2

/-- Two markings of one splitting differ along a path by an automorphism fixing the surface
word. -/
theorem exists_relatorAutomorphism_of_markings {o : ManifoldOrientation (𝓡 3) M} (hg : 2 ≤ g)
    (m m' : HeegaardMarking o g U V) :
    ∃ (s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2)) (P : Path m.base m'.base),
      s (orientableWord g) = orientableWord g ∧ ∀ j,
        fundamentalGroupMulEquivOfPath P (FreeGroup.lift (markingGen m) (s (FreeGroup.of j))) =
          markingGen m' j := by
  have := m.splitting.t2Space
  have : ConnectedSpace ↥(U ∩ V) :=
    isConnected_iff_connectedSpace.1 m.splitting.isConnected_inter
  have := m.splitting.connectedSpace (ι := Subtype.val) continuous_subtype_val
    (Subtype.range_coe : range (Subtype.val : ↥(U ∩ V) → M) = U ∩ V)
  have hS := isClosedTopologicalManifold_inter o m.splitting
  have hSo := isOrientableManifold_inter o m.splitting
  obtain ⟨y, e, x', x'', θ, c, w, ℓ, he, he0, hℓ, hR, hθ⟩ :=
    exists_puncturedMarking hS hSo hg m.generators
  obtain ⟨h, q, hh, hq⟩ := exists_homeomorph_of_markings m m' hg
  obtain ⟨H, f, hinj, h0, h1, hfy⟩ := exists_isotopy_apply_eq hS (h y) y
  have hf : PreservesSense o U V f := by
    rw [show (f : ↥(U ∩ V) → ↥(U ∩ V)) = fun z => H (1, z) from funext fun z => (h1 z).symm]
    exact PreservesSense.of_isotopy m.splitting H hinj h0
  have hor := (hh.comp m.splitting h.continuous h.injective f.continuous f.injective hf)
    |>.isOrientationPreservingAt_conj m.splitting (h.trans f).continuous (h.trans f).injective he
      (v := 0) (by simp [he0, hfy])
  obtain ⟨s, p, hsR, hs⟩ := exists_relatorAutomorphism he he0 θ w ℓ hℓ hR (h.trans f)
    (by simp [hfy]) hor
  let val : C(↥({y}ᶜ : Set ↥(U ∩ V)), ↥(U ∩ V)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hθ' : ∀ z, FundamentalGroup.map val x' (θ z) =
      fundamentalGroupMulEquivOfPath c (FreeGroup.lift (markingGen m) z) :=
    DFunLike.congr_fun (FreeGroup.ext_hom ((FundamentalGroup.map val x').comp θ.toMonoidHom)
      ((fundamentalGroupMulEquivOfPath c).toMonoidHom.comp (FreeGroup.lift (markingGen m)))
      fun j => by simp [markingGen, hθ, val])
  let τ := (⟨H, h0, h1⟩ : (ContinuousMap.id ↥(U ∩ V)).Homotopy
    (f : C(↥(U ∩ V), ↥(U ∩ V)))).evalAt (h m.base)
  let P : Path (h m.base) (x' : ↥(U ∩ V)) :=
    ((τ.cast rfl rfl).trans (c.map (h.trans f).continuous)).trans p
  have key : ∀ j,
      fundamentalGroupMulEquivOfPath c (FreeGroup.lift (markingGen m) (s (FreeGroup.of j))) =
        fundamentalGroupMulEquivOfPath P
          (FundamentalGroup.map (h : C(↥(U ∩ V), ↥(U ∩ V))) m.base (markingGen m j)) := by
    intro j
    rw [← hθ', hs, hθ', FreeGroup.lift_apply_of, map_equivOfPath]
    refine Eq.trans ?_ ((equivOfPath_trans _ p _).trans
      (congrArg (fundamentalGroupMulEquivOfPath p) (equivOfPath_trans _ _ _))).symm
    refine congrArg (fundamentalGroupMulEquivOfPath p)
      (congrArg (fundamentalGroupMulEquivOfPath (c.map (h.trans f).continuous)) ?_)
    refine Eq.trans ?_ (map_eq_equivOfPath_track H f h0 h1 _ _)
    generalize markingGen m j = z
    induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
  refine ⟨s, (c.trans P.symm).trans q, hsR, fun j => ?_⟩
  rw [equivOfPath_trans, equivOfPath_trans, key, equivOfPath_symm, MulEquiv.symm_apply_apply]
  exact hq j

/-- Standard generators carried along a path by an automorphism fixing the surface word are
standard. -/
theorem isStandardSurfaceGenerators_change {π π' : Type*} [Group π] [Group π']
    {v : Fin g × Fin 2 → π}
    (hv : CharacterVariety.IsStandardSurfaceGenerators (fun i => v (i, 0)) fun i => v (i, 1))
    (e : π ≃* π') (s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2))
    (hs : s (orientableWord g) = orientableWord g) :
    CharacterVariety.IsStandardSurfaceGenerators
      (fun i => e (FreeGroup.lift v (s (FreeGroup.of (i, 0)))))
      (fun i => e (FreeGroup.lift v (s (FreeGroup.of (i, 1))))) := by
  have hv0 : (fun p : Fin g × Fin 2 => ![v (p.1, 0), v (p.1, 1)] p.2) = v := by
    funext ⟨i, k⟩; fin_cases k <;> rfl
  have hlift : FreeGroup.lift (fun p : Fin g × Fin 2 =>
      ![e (FreeGroup.lift v (s (FreeGroup.of (p.1, 0)))),
        e (FreeGroup.lift v (s (FreeGroup.of (p.1, 1))))] p.2) =
      (e.toMonoidHom.comp (FreeGroup.lift v)).comp s.toMonoidHom := by
    refine FreeGroup.ext_hom _ _ fun ⟨i, k⟩ => ?_
    fin_cases k <;> simp
  have hsur := hv.surjective
  have hker := hv.ker_eq
  rw [hv0] at hsur hker
  constructor
  · rw [hlift]
    exact (e.surjective.comp hsur).comp s.surjective
  · have hinj : ∀ x, (e.toMonoidHom.comp (FreeGroup.lift v)) x = 1 ↔ FreeGroup.lift v x = 1 :=
      fun x => e.map_eq_one_iff
    ext x
    rw [hlift, MonoidHom.mem_ker, MonoidHom.comp_apply, hinj, ← MonoidHom.mem_ker, hker]
    have hmap : (Subgroup.normalClosure {orientableWord g}).map s.toMonoidHom =
        Subgroup.normalClosure {orientableWord g} := by
      rw [Subgroup.map_normalClosure _ _ s.surjective, image_singleton, MulEquiv.coe_toMonoidHom,
        hs]
    conv_lhs => rw [← hmap]
    exact Subgroup.mem_map_iff_mem s.injective

variable {o : Manifold.Orientation (𝓡 3) M}

/-- A basis with the sense of a boundary moves along a path and an automorphism fixing the
surface word. -/
theorem hasBoundaryBasis_change {z z' : ↥(U ∩ V)}
    {v : Fin g × Fin 2 → FundamentalGroup ↥(U ∩ V) z}
    (hv : Bridge.HasBoundaryBasis o U V v) (P : Path z z')
    (s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2))
    (hs : s (orientableWord g) = orientableWord g) :
    Bridge.HasBoundaryBasis o U V fun j =>
      fundamentalGroupMulEquivOfPath P (FreeGroup.lift v (s (FreeGroup.of j))) := by
  obtain ⟨φ, h, x, θ, c, hR, hgen⟩ := hv
  refine ⟨φ, h, x, s.trans θ, P.symm.trans c, by rwa [MulEquiv.trans_apply, hs], fun j => ?_⟩
  rw [MulEquiv.trans_apply, equivOfPath_trans, equivOfPath_symm, MulEquiv.symm_apply_apply]
  generalize s (FreeGroup.of j) = u
  exact DFunLike.congr_fun (FreeGroup.ext_hom
    ((FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
      C(({Bridge.boundaryPlane h 0}ᶜ : Set ↥(U ∩ V)), ↥(U ∩ V))) x).comp θ.toMonoidHom)
    ((fundamentalGroupMulEquivOfPath c).toMonoidHom.comp (FreeGroup.lift v))
    fun i => by simp [hgen]) u

/-- The generators of every marking of genus at least two have a basis with the sense of a
boundary. -/
theorem hasBoundaryBasis_markingGen [T2Space M] [ConnectedSpace M] (hg : 2 ≤ g)
    (m : HeegaardMarking o.toOther g U V) :
    Bridge.HasBoundaryBasis o U V (markingGen m) := by
  obtain ⟨m', hm'⟩ := Bridge.exists_heegaardMarking_hasBoundaryBasis (o := o)
    m.splitting
  obtain ⟨s, P, hs, h⟩ := exists_relatorAutomorphism_of_markings hg m' m
  rw [← show (fun j => fundamentalGroupMulEquivOfPath P
    (FreeGroup.lift (markingGen m') (s (FreeGroup.of j)))) = markingGen m from funext h]
  exact hasBoundaryBasis_change hm' P s hs

variable {o : ManifoldOrientation (𝓡 3) M}

/-- The words of the first handlebody of generators changed by an automorphism, in the free
generators of either marking. -/
theorem exists_leftWord_change (m m' : HeegaardMarking o g U V) (P : Path m.base m'.base)
    (s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2))
    (h : ∀ j, fundamentalGroupMulEquivOfPath P
      (FreeGroup.lift (markingGen m) (s (FreeGroup.of j))) = markingGen m' j) :
    ∃ α : FreeGroup (Fin g) ≃* FreeGroup (Fin g), ∀ x,
      FreeGroup.lift m.leftWord (s x) = α (FreeGroup.lift m'.leftWord x) := by
  let iU : C(↥(U ∩ V), U) := ⟨Set.inclusion inter_subset_left, continuous_inclusion _⟩
  let α := (m.freeLeft.trans (fundamentalGroupMulEquivOfPath (P.map iU.continuous))).trans
    m'.freeLeft.symm
  refine ⟨α.symm, fun x => (MulEquiv.eq_symm_apply α).2 (DFunLike.congr_fun
    (FreeGroup.ext_hom (α.toMonoidHom.comp ((FreeGroup.lift m.leftWord).comp s.toMonoidHom))
      (FreeGroup.lift m'.leftWord) fun j => ?_) x)⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.lift_apply_of]
  rw [m.lift_leftWord, HeegaardMarking.leftWord, ← markingGen, ← h]
  simp only [α, MulEquiv.trans_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  exact congrArg m'.freeLeft.symm (map_equivOfPath iU P _).symm

/-- The words of the second handlebody of generators changed by an automorphism, in the free
generators of either marking. -/
theorem exists_rightWord_change (m m' : HeegaardMarking o g U V) (P : Path m.base m'.base)
    (s : FreeGroup (Fin g × Fin 2) ≃* FreeGroup (Fin g × Fin 2))
    (h : ∀ j, fundamentalGroupMulEquivOfPath P
      (FreeGroup.lift (markingGen m) (s (FreeGroup.of j))) = markingGen m' j) :
    ∃ β : FreeGroup (Fin g) ≃* FreeGroup (Fin g), ∀ x,
      FreeGroup.lift m.rightWord (s x) = β (FreeGroup.lift m'.rightWord x) := by
  let iV : C(↥(U ∩ V), V) := ⟨Set.inclusion inter_subset_right, continuous_inclusion _⟩
  let β := (m.freeRight.trans (fundamentalGroupMulEquivOfPath (P.map iV.continuous))).trans
    m'.freeRight.symm
  refine ⟨β.symm, fun x => (MulEquiv.eq_symm_apply β).2 (DFunLike.congr_fun
    (FreeGroup.ext_hom (β.toMonoidHom.comp ((FreeGroup.lift m.rightWord).comp s.toMonoidHom))
      (FreeGroup.lift m'.rightWord) fun j => ?_) x)⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, FreeGroup.lift_apply_of]
  rw [m.lift_rightWord, HeegaardMarking.rightWord, ← markingGen, ← h]
  simp only [β, MulEquiv.trans_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply]
  exact congrArg m'.freeRight.symm (map_equivOfPath iV P _).symm

end FarTopology.InstantonClosed.Casson
