import Canon.Bridge.Proofs.KhovanovRozansky.MarkedDegrees
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedEdges
import Canon.Bridge.Proofs.KhovanovRozansky.MarkedProjection
import Canon.Bridge.Proofs.KhovanovRozansky.OutsideClosure
import Canon.Bridge.Proofs.KhovanovRozansky.Parity
import Canon.Lemmas.KhovanovRozansky.ComplexFinite
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Induced

/-!
# The isomorphism of the two link homologies on classes

The projection of the chains of the translated code to those of the minimal marking induces a
bijection from the homology of the translated code to the link homology of a diagram of a link.
Through it the class over a cycle of a marked diagram is, up to the sign of the marking, the class
over its translation.

## Main definitions

* `Canon.Bridge.KhovanovRozansky.homologyMap`: the map of homology.

## Main results

* `Canon.Bridge.KhovanovRozansky.homologyMap_bijective`: it is bijective.
* `Canon.Bridge.KhovanovRozansky.exists_represents_forget`: the classes over marked cycles.
-/

noncomputable section

namespace Canon.Bridge.KhovanovRozansky

open scoped Manifold
open _root_.KhovanovRozansky (LinkMarking minimalMarking Represents linkHomology parityInclusion
  linkOrientation)
open Canon.LinkHomology.KhovanovRozansky (CubeChain resolutionParity cubePart complexCycles
  complexBoundaries factorizationDifferential linkCubeDifferential factorizationBoundaries
  factorizationCycles khovanovRozanskyHomology)

variable (n : ℕ)

section Cycles

variable {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} (hm : AllLoopsMarked m)

/-- The translation of a chain of a marked diagram, with the marks erased. -/
def translatedForget : m.Chain n →ₗ[ℚ] CubeChain (X.1.toLinkDiagram X.2) :=
  (toLinkMarking X.2 m).forget hm ∘ₗ (chainEquiv m n hm).toLinearMap

/-- Erasing the marks commutes with the differential of the factorizations. -/
theorem translatedForget_factorDifferential (v : m.Chain n) :
    translatedForget n hm (m.factorDifferential n v) =
      factorizationDifferential n _ (translatedForget n hm v) :=
  (congrArg _ (chainEquiv_factorDifferential m n hm v)).trans
    (Canon.LinkHomology.KhovanovRozansky.LinkMarking.forget_totalDifferential_eq
      (toLinkMarking X.2 m) hm n _)

/-- Erasing the marks commutes with the maps of the edges up to the exchange homotopy. -/
theorem translatedForget_edgeDifferential {v : m.Chain n} (hv : m.factorDifferential n v = 0) :
    translatedForget n hm (m.edgeDifferential n v) =
      linkCubeDifferential n _ (translatedForget n hm v) +
        factorizationDifferential n _ (translatedForget n hm (edgeHomotopy m n v)) := by
  have he := edgeDifferential_eq_add m n hm v
  rw [hv, map_zero, add_zero] at he
  have h := congrArg ((toLinkMarking X.2 m).forget hm) he
  rw [map_add] at h
  exact h.trans (congrArg₂ (· + ·)
    (Canon.LinkHomology.KhovanovRozansky.LinkMarking.forget_edgeDifferential_eq
      (toLinkMarking X.2 m) hm n _) (translatedForget_factorDifferential n hm _))

/-- A cycle of a marked diagram is one of its translation. -/
theorem isCycle_iff (ε : ZMod 2) (i j : ℤ) (v : m.Chain n) :
    m.IsCycle n ε i j v ↔ chainEquiv m n hm v ∈ (toLinkMarking X.2 m).part n ε i j ∧
      (toLinkMarking X.2 m).totalDifferential n (chainEquiv m n hm v) = 0 ∧
      (toLinkMarking X.2 m).edgeDifferential n (chainEquiv m n hm v) ∈
        LinearMap.range ((toLinkMarking X.2 m).totalDifferential n) := by
  have hd : ∀ u, chainEquiv m n hm (m.factorDifferential n u) =
      (toLinkMarking X.2 m).totalDifferential n (chainEquiv m n hm u) :=
    chainEquiv_factorDifferential m n hm
  have he := edgeDifferential_eq_add m n hm v
  rw [_root_.KhovanovRozansky.LinkMarking.IsCycle, mem_part_chainEquiv_iff]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨h0, u, hu⟩
    refine ⟨by rw [← hd, h0, map_zero], chainEquiv m n hm (u - edgeHomotopy m n v), ?_⟩
    rw [h0, map_zero, add_zero, hd, ← hu, hd] at he
    rw [map_sub, map_sub, he, add_sub_cancel_right]
  · rintro ⟨h0, u, hu⟩
    have hv : m.factorDifferential n v = 0 := (chainEquiv m n hm).injective
      (by rw [hd, h0, map_zero])
    refine ⟨hv, (chainEquiv m n hm).symm u + edgeHomotopy m n v,
      (chainEquiv m n hm).injective ?_⟩
    rw [he, hv, map_zero, add_zero, ← hu, map_add, map_add, hd, LinearEquiv.apply_symm_apply]

/-- The translated erasing of a cycle is a cocycle of the translated code. -/
theorem translatedForget_mem_complexCycles {i j : ℤ} {v : m.Chain n}
    (h : m.IsCycle n (resolutionParity (X.1.toLinkDiagram X.2)) i j v) :
    translatedForget n hm v ∈ complexCycles n (X.1.toLinkDiagram X.2) i j := by
  obtain ⟨hpart, h0, u, hu⟩ := (isCycle_iff n hm _ i j v).1 h
  have hF := Canon.LinkHomology.KhovanovRozansky.LinkMarking.forget_mem_cubePart
    (toLinkMarking X.2 m) hm n hpart
  refine ⟨⟨hF, ?_⟩,
    Canon.LinkHomology.KhovanovRozansky.mem_factorizationBoundaries_of_mem_range
    (Canon.LinkHomology.KhovanovRozansky.linkCubeDifferential_mem_part hF)
    ⟨(toLinkMarking X.2 m).forget hm u, ?_⟩⟩
  · exact (Canon.LinkHomology.KhovanovRozansky.LinkMarking.forget_totalDifferential_eq
      (toLinkMarking X.2 m) hm n _
      ).symm.trans ((congrArg _ h0).trans (map_zero _))
  · exact (Canon.LinkHomology.KhovanovRozansky.LinkMarking.forget_totalDifferential_eq
      (toLinkMarking X.2 m) hm n _
      ).symm.trans ((congrArg _ hu).trans
        (Canon.LinkHomology.KhovanovRozansky.LinkMarking.forget_edgeDifferential_eq
      (toLinkMarking X.2 m) hm n _))

end Cycles

variable (X : Σ P : Diagram.PD, P.Orientation)

/-- The marking with one mark on every segment and component. -/
abbrev fullLinkMarking : LinkMarking X := fullMarking X.1

theorem allLoopsMarked_fullMarking : AllLoopsMarked (fullLinkMarking X) := fun _ => one_pos

theorem closingChoice_fullMarking :
    closingChoice (allLoopsMarked_fullMarking X) =
      Canon.LinkHomology.KhovanovRozansky.LinkMarking.circleRow
        (toLinkMarking X.2 (fullLinkMarking X)) (allLoopsMarked_fullMarking X) := by
  funext l
  refine Canon.LinkHomology.KhovanovRozansky.LinkMarking.arc_ext _
    ((arcs_closingChoice (allLoopsMarked_fullMarking X) l).trans ?_)
  refine Eq.trans ?_ (congrArg Prod.snd
    (Canon.LinkHomology.KhovanovRozansky.LinkMarking.circleRow_get
    (toLinkMarking X.2 (fullLinkMarking X)) (allLoopsMarked_fullMarking X) l)).symm
  refine congrArg MvPolynomial.X (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq ?_)))
  exact Subsingleton.elim (α := Fin 1) _ _

/-- The projection of the erasing of the full marking. -/
theorem projection_translatedForget (v : (fullLinkMarking X).Chain n) :
    projection X n (translatedForget n (allLoopsMarked_fullMarking X) v) =
      closingSign (fullLinkMarking X) • (fullLinkMarking X).forget n v := by
  have h := projection_forgetAlong n (allLoopsMarked_fullMarking X) v
  rw [closingChoice_fullMarking] at h
  exact h

/-- Every chain of the translated code is over one of the full marking. -/
theorem translatedForget_surjective :
    Function.Surjective (translatedForget n (allLoopsMarked_fullMarking X)) := fun x => by
  choose y hy using fun s =>
    Canon.LinkHomology.KhovanovRozansky.LinkMarking.forgetResolution_surjective
    (toLinkMarking X.2 (fullLinkMarking X)) (allLoopsMarked_fullMarking X) (x s)
  refine ⟨(chainEquiv _ n (allLoopsMarked_fullMarking X)).symm y, funext fun s => ?_⟩
  exact (congrFun (congrArg _ (LinearEquiv.apply_symm_apply _ y)) s).trans
    ((Canon.LinkHomology.KhovanovRozansky.LinkMarking.forget_apply
      (toLinkMarking X.2 (fullLinkMarking X)) (allLoopsMarked_fullMarking X) y s).trans (hy s))

/-- The projection commutes with the differential of the factorizations. -/
theorem projection_factorizationDifferential (x : CubeChain (X.1.toLinkDiagram X.2)) :
    projection X n (factorizationDifferential n _ x) =
      (minimalMarking X).factorDifferential n (projection X n x) := by
  obtain ⟨v, rfl⟩ := translatedForget_surjective n X x
  rw [← translatedForget_factorDifferential, projection_translatedForget,
    projection_translatedForget, map_zsmul,
    _root_.KhovanovRozansky.LinkMarking.forget_factorDifferential (allLoopsMarked_fullMarking X)]

variable {X} {n}

/-- A factorization cycle has a cycle of the full marking over it, of its degrees. -/
theorem exists_cycle_over {i j : ℤ} {z : CubeChain (X.1.toLinkDiagram X.2)}
    (hz : z ∈ factorizationCycles n (X.1.toLinkDiagram X.2) i j) :
    ∃ v : (fullLinkMarking X).Chain n,
      (fullLinkMarking X).HasTridegree n (resolutionParity (X.1.toLinkDiagram X.2)) i j v ∧
      (fullLinkMarking X).factorDifferential n v = 0 ∧
      translatedForget n (allLoopsMarked_fullMarking X) v = z := by
  obtain ⟨y, hy, hyz, hy0⟩ := Canon.LinkHomology.KhovanovRozansky.LinkMarking.exists_forget_eq
    (toLinkMarking X.2 (fullLinkMarking X)) (allLoopsMarked_fullMarking X) n hz.1 hz.2
  obtain ⟨v, rfl⟩ := (chainEquiv _ n (allLoopsMarked_fullMarking X)).surjective y
  refine ⟨v, (mem_part_chainEquiv_iff _ n (allLoopsMarked_fullMarking X) v _ i j).1 hy,
    (chainEquiv _ n (allLoopsMarked_fullMarking X)).injective ?_, hyz⟩
  rw [map_zero]
  exact (chainEquiv_factorDifferential _ n (allLoopsMarked_fullMarking X) v).trans hy0

/-- The projection of a factorization cycle has its degrees and is one. -/
theorem projection_cycle {i j : ℤ} {z : CubeChain (X.1.toLinkDiagram X.2)}
    (hz : z ∈ factorizationCycles n (X.1.toLinkDiagram X.2) i j) :
    (minimalMarking X).HasTridegree n (resolutionParity (X.1.toLinkDiagram X.2)) i j
        (projection X n z) ∧
      (minimalMarking X).factorDifferential n (projection X n z) = 0 ∧
      ∃ u, projection X n (linkCubeDifferential n _ z) =
        (minimalMarking X).edgeDifferential n (projection X n z) +
          (minimalMarking X).factorDifferential n u := by
  obtain ⟨v, hv, hv0, rfl⟩ := exists_cycle_over hz
  have hm := allLoopsMarked_fullMarking X
  refine ⟨?_, ?_, -projection X n (translatedForget n hm (edgeHomotopy _ n v)), ?_⟩
  · rw [projection_translatedForget]
    exact hasTridegree_zsmul (hv.forget hm) _
  · rw [← projection_factorizationDifferential, ← translatedForget_factorDifferential, hv0,
      map_zero, map_zero]
  · rw [map_neg, ← projection_factorizationDifferential, ← sub_eq_add_neg, eq_sub_iff_add_eq,
      ← map_add, ← translatedForget_edgeDifferential n hm hv0, projection_translatedForget,
      projection_translatedForget, map_zsmul,
      _root_.KhovanovRozansky.LinkMarking.forget_edgeDifferential hm]

/-- The projection of a cocycle is a cycle. -/
theorem isCycle_projection {i j : ℤ} {w : CubeChain (X.1.toLinkDiagram X.2)}
    (hw : w ∈ complexCycles n (X.1.toLinkDiagram X.2) i j) :
    (minimalMarking X).IsCycle n (resolutionParity (X.1.toLinkDiagram X.2)) i j
      (projection X n w) := by
  obtain ⟨h1, h2, u, hu⟩ := projection_cycle hw.1
  obtain ⟨x, -, hx⟩ := hw.2
  refine ⟨h1, h2, projection X n x - u, ?_⟩
  rw [map_sub, ← projection_factorizationDifferential, hx, hu, add_sub_cancel_right]

/-- The projection of a coboundary represents zero. -/
theorem represents_projection_boundary {i j : ℤ} {w : CubeChain (X.1.toLinkDiagram X.2)}
    (hw : w ∈ complexCycles n (X.1.toLinkDiagram X.2) i j)
    (hb : w ∈ complexBoundaries n (X.1.toLinkDiagram X.2) i j) :
    Represents n X (resolutionParity (X.1.toLinkDiagram X.2)) i j (projection X n w) 0 := by
  obtain ⟨h1, h2, -⟩ := isCycle_projection hw
  obtain ⟨a, ⟨x, -, rfl⟩, b, ⟨z, hz, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
  obtain ⟨h3, h4, u, hu⟩ := projection_cycle hz
  refine _root_.KhovanovRozansky.represents_zero_of_eq h1 h2 h3 h4 (x := projection X n x + u) ?_
  rw [map_add, map_add, projection_factorizationDifferential, hu]
  abel

/-- The class of the link homology that the projection of a cocycle represents. -/
def cocycleClass (i j : ℤ) :
    complexCycles n (X.1.toLinkDiagram X.2) i j →ₗ[ℚ] linkHomology n X.1 X.2 i j where
  toFun w := (_root_.KhovanovRozansky.exists_represents (isCycle_projection w.2)).choose
  map_add' v w := by
    refine ((_root_.KhovanovRozansky.exists_represents
      (isCycle_projection (v + w).2)).choose_spec).eq ?_
    rw [Submodule.coe_add, map_add]
    exact (_root_.KhovanovRozansky.exists_represents (isCycle_projection v.2)).choose_spec.add
      (_root_.KhovanovRozansky.exists_represents (isCycle_projection w.2)).choose_spec
  map_smul' r w := by
    refine ((_root_.KhovanovRozansky.exists_represents
      (isCycle_projection (r • w).2)).choose_spec).eq ?_
    rw [Submodule.coe_smul, map_smul]
    exact (_root_.KhovanovRozansky.exists_represents (isCycle_projection w.2)).choose_spec.smul r

theorem represents_cocycleClass {i j : ℤ} (w : complexCycles n (X.1.toLinkDiagram X.2) i j) :
    Represents n X (resolutionParity (X.1.toLinkDiagram X.2)) i j (projection X n w)
      (cocycleClass i j w) :=
  (_root_.KhovanovRozansky.exists_represents (isCycle_projection w.2)).choose_spec

variable (X n) in
/-- The map from the homology of the translated code to the link homology. -/
def homologyMap (i j : ℤ) :
    khovanovRozanskyHomology n (X.1.toLinkDiagram X.2) i j →ₗ[ℚ] linkHomology n X.1 X.2 i j :=
  Submodule.liftQ _ (cocycleClass i j) fun w hw =>
    (represents_cocycleClass w).eq (represents_projection_boundary w.2 hw)

theorem homologyMap_mk {i j : ℤ} (w : complexCycles n (X.1.toLinkDiagram X.2) i j) :
    homologyMap n X i j (Submodule.Quotient.mk w) = cocycleClass i j w :=
  rfl

variable {m : LinkMarking X} (hm : AllLoopsMarked m)

/-- After the marks are erased a cycle represents, up to the sign of the marking, the class over
its translation. -/
theorem exists_represents_forget {i j : ℤ} {v : m.Chain n}
    (h : m.IsCycle n (resolutionParity (X.1.toLinkDiagram X.2)) i j v) :
    Represents n X (resolutionParity (X.1.toLinkDiagram X.2)) i j (m.forget n v)
      ((closingSign m : ℚ) • homologyMap n X i j (Submodule.Quotient.mk
        (⟨_, translatedForget_mem_complexCycles n hm h⟩ :
          complexCycles n (X.1.toLinkDiagram X.2) i j))) := by
  rw [homologyMap_mk]
  obtain ⟨hpart, h0, -⟩ := (isCycle_iff n hm _ i j v).1 h
  have hcirc : (toLinkMarking X.2 m).IsCircleChoice
      (Canon.LinkHomology.KhovanovRozansky.LinkMarking.circleRow (toLinkMarking X.2 m) hm) :=
    fun l => ⟨_, congrArg Prod.snd
      (Canon.LinkHomology.KhovanovRozansky.LinkMarking.circleRow_get (toLinkMarking X.2 m) hm l)⟩
  have hd : (toLinkMarking X.2 m).forgetAlong (closingChoice hm) (chainEquiv m n hm v) -
      translatedForget n hm v ∈ factorizationBoundaries n (X.1.toLinkDiagram X.2) i j :=
    Canon.LinkHomology.KhovanovRozansky.LinkMarking.forgetAlong_sub_mem n hcirc
      (isCircleChoice_closingChoice hm) hpart h0
  obtain ⟨x, hx, hxe⟩ := hd
  have hsq : factorizationDifferential n _ (factorizationDifferential n _ x) = 0 :=
    funext fun s => Canon.LinkHomology.KhovanovRozansky.resolutionDifferential_sq _ n s (x s)
  obtain ⟨htri, h4, -⟩ := projection_cycle (n := n) (i := i) (j := j)
    ⟨factorizationDifferential_mem hx, hsq⟩
  have hb : Represents n X (resolutionParity (X.1.toLinkDiagram X.2)) i j
      (projection X n (factorizationDifferential n _ x)) 0 :=
    _root_.KhovanovRozansky.represents_zero_of_eq htri h4 (z := 0)
      (fun _ a ha => absurd ha (by simp)) (map_zero _) (x := projection X n x)
      (by rw [map_zero, add_zero, projection_factorizationDifferential])
  have hv : closingSign m • m.forget n v = projection X n (translatedForget n hm v) +
      projection X n (factorizationDifferential n _ x) := by
    rw [hxe, ← map_add, add_sub_cancel]
    exact (projection_forgetAlong n hm v).symm
  have hsum := (represents_cocycleClass
    (⟨_, translatedForget_mem_complexCycles n hm h⟩ : complexCycles n _ i j)).add hb
  rw [add_zero, ← hv, ← Int.cast_smul_eq_zsmul ℚ] at hsum
  have := hsum.smul (closingSign m : ℚ)
  rwa [smul_smul, ← Int.cast_mul, closingSign_mul_self, Int.cast_one, one_smul] at this

/-- Every class of the parity of the circles is in the image. -/
theorem exists_homologyMap_eq {i j : ℤ}
    (y : (_root_.KhovanovRozansky.linkComplex n X.1 X.2
      (resolutionParity (X.1.toLinkDiagram X.2)) j).homology i) :
    ∃ x, homologyMap n X i j x = parityInclusion n X i j _ y := by
  have hm := allLoopsMarked_fullMarking X
  have hA : ∀ a, (fullLinkMarking X).IsClosingArc a := fun a => by
    have h := List.get_mem (fullLinkMarking X).linkArcs a
    obtain ⟨l, hl⟩ := List.mem_ofFn.1 (arcs_fullMarking X.1 X.2 ▸ h :
      (fullLinkMarking X).linkArcs.get a ∈ List.ofFn fun l : Fin X.1.loops =>
        (markMap X.1 X.2 (.inr l), markMap X.1 X.2 (.inr l)))
    exact ⟨l, ⟨0, one_pos⟩, ⟨0, one_pos⟩, rfl, rfl, hl.symm⟩
  have hθ : Function.Bijective
      (_root_.KhovanovRozansky.LinkMarking.markImage (m := fullLinkMarking X)) := by
    constructor
    · rintro (p | ⟨e, r⟩ | ⟨l, r⟩) (p' | ⟨e', r'⟩ | ⟨l', r'⟩) he
      all_goals try exact isEmptyElim (by assumption : Fin 0 ⊕ Fin 0)
      · obtain rfl : e = e' := congrArg (fun x => x.1)
          (Sum.inl_injective (Sum.inr_injective (Sum.inr_injective he)))
        obtain rfl : r = r' := by
          obtain ⟨d | q, hd⟩ := e
          · exact Subsingleton.elim (α := Fin 1) r r'
          · exact isEmptyElim q
        rfl
      · exact absurd he Sum.inr_ne_inl
      · exact absurd he Sum.inl_ne_inr
      · obtain rfl : l = l' := Sum.inl_injective he
        obtain rfl : r = r' := Subsingleton.elim (α := Fin 1) r r'
        rfl
    · rintro (l | (p | ⟨e, r⟩ | ⟨l, r⟩))
      · exact ⟨(fullLinkMarking X).loopMark _ l ⟨0, one_pos⟩, rfl⟩
      · exact isEmptyElim p
      · obtain ⟨d | q, hd⟩ := e
        · refine ⟨(fullLinkMarking X).arcMark _ ⟨.inl d, hd⟩ ⟨0, one_pos⟩, ?_⟩
          refine congrArg (fun k => Sum.inr ((minimalMarking X).arcMark
            (linkOrientation X.1 X.2) ⟨.inl d, hd⟩ k)) (Fin.ext ?_)
          show 0 = (r : ℕ)
          have := r.2
          simp only [minimalMarking, _root_.KhovanovRozansky.Marking.minimal] at this ⊢
          split at this <;> omega
        · exact isEmptyElim q
      · exact r.elim0
  obtain ⟨u, hu, huy⟩ := _root_.KhovanovRozansky.exists_isCycle_represents y
  obtain ⟨Ω, hΩ, hΩd, hΩe, hΩt⟩ :=
    _root_.KhovanovRozansky.LinkMarking.exists_lift (n := n) hm hA hθ
  have hcyc : (fullLinkMarking X).IsCycle n (resolutionParity (X.1.toLinkDiagram X.2)) i j
      (Ω u) := by
    obtain ⟨h1, h2, x, hx⟩ := hu
    exact ⟨hΩt _ _ _ _ h1, by rw [hΩd, h2, map_zero], Ω x, by rw [hΩe, ← hx, hΩd]⟩
  have h := exists_represents_forget hm hcyc
  rw [hΩ] at h
  exact ⟨_, (map_smul (homologyMap n X i j) _ _).trans (h.eq huy)⟩

/-- On a diagram of a link the map of homology is bijective. -/
theorem homologyMap_bijective {k : ℕ}
    {L : _root_.Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k}
    (hD : X.1.IsDiagramOf X.2 L) (i j : ℤ) : Function.Bijective (homologyMap n X i j) := by
  have h2 : resolutionParity (X.1.toLinkDiagram X.2) = 0 ∨
      resolutionParity (X.1.toLinkDiagram X.2) = 1 :=
    (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _
  have hv := fun e he => subsingleton_homology_linkComplex n hD (e := e) he i j
  have hex : ∀ e, resolutionParity (X.1.toLinkDiagram X.2) = e →
      ∀ a, ∃ x, homologyMap n X i j x = parityInclusion n X i j e a := by
    rintro _ rfl a
    exact exists_homologyMap_eq a
  have hsurj : Function.Surjective (homologyMap n X i j) := by
    rintro ⟨a, b⟩
    rcases h2 with h | h <;> rw [h] at hv
    · have := hv 1 (by decide)
      obtain ⟨x, hx⟩ := hex 0 h a
      exact ⟨x, hx.trans (Prod.ext rfl (Subsingleton.elim _ _))⟩
    · have := hv 0 (by decide)
      obtain ⟨x, hx⟩ := hex 1 h b
      exact ⟨x, hx.trans (Prod.ext (Subsingleton.elim _ _) rfl)⟩
  obtain ⟨e⟩ := nonempty_linkHomology_linearEquiv n hD i j
  have := _root_.KhovanovRozansky.finite_homology_linkComplex n X.1 X.2 0 i j
  have := _root_.KhovanovRozansky.finite_homology_linkComplex n X.1 X.2 1 i j
  have : Module.Finite ℚ (linkHomology n X.1 X.2 i j) :=
    Module.Finite.prod
  have hinj : Function.Injective (homologyMap n X i j ∘ₗ e.toLinearMap) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (hsurj.comp e.surjective)
  refine ⟨fun a b hab => ?_, hsurj⟩
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  exact congrArg e (hinj hab)

end Canon.Bridge.KhovanovRozansky
