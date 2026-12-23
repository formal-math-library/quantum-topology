/-
The foam homology of drawn links read as Khovanov homology, with the maps of cobordisms.
-/
import Canon.Bridge.Proofs.KhRTwo.Agreement
import Canon.Bridge.Proofs.KhRTwo.Clauses.Classes
import Canon.Bridge.Proofs.KhRTwo.Comparison

/-!
# Foam homology read as Khovanov homology

Over a field of characteristic zero the foam homology of a drawn link is, by a chosen comparison,
the Khovanov homology of the record of its mirror image, and a foam map that agrees with a cobordism
acts by the map of the mirror image of the cobordism, up to one sign.

## Main definitions and results

* `KhRTwo.reading`: the isomorphism.
* `KhRTwo.exists_sign_reading`: the maps of cobordisms.
-/

noncomputable section

open BarNatan FoamCat GlFoam Lasagna
open scoped Manifold TensorProduct DirectSum
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section choices

variable (so : StateOrders) (k : Type) [Field k] [CharZero k] (X : DrawnLink)

/-- A comparison of the complexes of a drawn link. -/
def comparison : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X :=
  (exists_isComparison X).choose

theorem isComparison_comparison : IsComparison X (comparison X) :=
  (exists_isComparison X).choose_spec

/-- The classes of reduced cycles. -/
def classMap (i j : ℤ) : reducedCycles X i j →ₗ[ℤ] khTotal so (mirrorRecord X).diagram i :=
  (exists_isClassMap (isComparison_comparison X) i j so).choose

theorem isClassMap_classMap (i j : ℤ) :
    IsClassMap (isComparison_comparison X) (classMap so X i j) :=
  (exists_isClassMap (isComparison_comparison X) i j so).choose_spec

/-- The classes of foams as classes of Khovanov homology. -/
def classEquiv (i j : ℤ) : (X.diagram.specialHomology 2 ℤ k i j : Type) ≃ₗ[k]
    ↥((khPart so (mirrorRecord X).diagram i (-j)).baseChange k) :=
  (exists_classEquiv k (isClassMap_classMap so X i j)).choose

theorem classEquiv_mk {i j : ℤ} (q) :
    (classEquiv so k X i j (Submodule.Quotient.mk ⟨1 ⊗ₜ q.1, FlatClasses.tmul_mem q.2 1⟩) :
      k ⊗[ℤ] khTotal so (mirrorRecord X).diagram i) = 1 ⊗ₜ classMap so X i j q :=
  (exists_classEquiv k (isClassMap_classMap so X i j)).choose_spec q

/-- **The foam homology of a drawn link** is the Khovanov homology of the record of its mirror
image. -/
def reading (p : ℤ × ℤ) : ↥(KhR.part 2 k X.diagram p) ≃ₗ[k]
    ↥((khPart so (mirrorRecord X).diagram p.1 (-p.2)).baseChange k) :=
  (LinearEquiv.ofInjective (KhR.of 2 k X.diagram p.1 p.2)
    (KhR.of_injective p.1 p.2)).symm ≪≫ₗ classEquiv so k X p.1 p.2

variable {X}

theorem reading_eq_of_lof {p : ℤ × ℤ} (x : KhR.part 2 k X.diagram p)
    (ξ : (X.diagram.specialHomology 2 ℤ k p.1 p.2 : Type))
    (h : x.1 = KhR.of 2 k X.diagram p.1 p.2 ξ) :
    reading so k X p x = classEquiv so k X p.1 p.2 ξ :=
  congrArg (classEquiv so k X p.1 p.2) ((LinearEquiv.symm_apply_eq _).2 (Subtype.ext h))

end choices

/-! ### Maps of cobordisms -/

variable {so : StateOrders} {X Y : DrawnLink} {d : ℤ} {S : Knot.LinkCobordism X.link Y.link}
  {F : GradedChainMap 2 X.diagram Y.diagram d} {ε : ℤˣ} {m : ℤ}

theorem exists_cycleStates_eq_comparison {i j : ℤ} (q : reducedCycles X i j) :
    ∃ z, classMap so X i j q = cycleClass so (mirrorRecord X) i z ∧ ∀ x,
      q.1 = Submodule.Quotient.mk x → cycleStates so (mirrorRecord X) i z = comparison X i x := by
  obtain ⟨z, hz⟩ := exists_cycleStates_eq_reducedStates (so := so) (isComparison_comparison X) q
  exact ⟨z, isClassMap_classMap so X i j q z hz, fun x hx =>
    hz.trans (congrArg (reducedStates _ i) hx)⟩

/-- On integral classes the map `F` of foams is `ε` times the map of the mirror image of `S`, up to
elements that `m` kills. -/
def ActsBy (so : StateOrders) (S : Knot.LinkCobordism X.link Y.link)
    (F : GradedChainMap 2 X.diagram Y.diagram d) (ε : ℤˣ) (m : ℤ) : Prop :=
  ∀ (i j j' : ℤ) (q : reducedCycles X i j) (q' : reducedCycles Y i j') (x : X.diagram.Chain 2 ℤ i),
    q.1 = Submodule.Quotient.mk x → q'.1 = Submodule.Quotient.mk (F.toFun i x) →
      m • (classMap so Y i j' q' - (ε : ℤ) • (DrawnRecord.khMap so (mirrorRecord X) (mirrorRecord Y)
        (mirrorCobordism S) i).hom (classMap so X i j q)) = 0

/-- Maps of foams that agree with a cobordism act on integral classes by the map of its mirror
image, up to one sign and torsion. -/
theorem exists_actsBy (hF : Agrees S F) : ∃ ε m, m ≠ 0 ∧ ActsBy so S F ε m := by
  obtain ⟨-, -, ψ, -, -, hψ, -⟩ := id hF
  obtain ⟨ε, m, hm, h⟩ := hF.agreesUnder (isComparison_comparison X) (isComparison_comparison Y) hψ
  obtain ⟨ε', h'⟩ := exists_sign_khMap_cycleClass (so := so) (M := mirrorRecord X)
    (N := mirrorRecord Y) hψ
  refine ⟨ε' * ε, m, hm, fun i j j' q q' x hq hq' => ?_⟩
  obtain ⟨z, hz, hx⟩ := exists_cycleStates_eq_comparison (so := so) q
  obtain ⟨w, hw, hy⟩ := exists_cycleStates_eq_comparison (so := so) q'
  have e := h' i m ((ε : ℤ) • z) w (by
    rw [map_zsmul, map_zsmul, hx x hq, hy _ hq']
    exact h i x (hx x hq ▸ khovanovDifferential_cycleStates z))
  rw [map_zsmul, map_zsmul] at e
  rw [hz, hw, Units.val_mul, mul_smul]
  exact e

/-- The images of reduced cycles of one bidegree. -/
theorem exists_reducedCycles_map (F : GradedChainMap 2 X.diagram Y.diagram d) {i j : ℤ}
    (q : reducedCycles X i j) :
    ∃ (q' : reducedCycles Y i (j + d)) (x : X.diagram.Chain 2 ℤ i),
      q.1 = Submodule.Quotient.mk x ∧ q'.1 = Submodule.Quotient.mk (F.toFun i x) := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hq⟩ := q
  refine ⟨⟨Submodule.Quotient.mk (F.toFun i x), ⟨_, F.shifts i j x hx, rfl⟩, ?_⟩, x, rfl, rfl⟩
  have h : X.diagram.differential 2 ℤ i (i + 1) x ∈ DrawnDiagram.augmentationIdeal 2 ℤ •
      (⊤ : Submodule (SymPoly 2 ℤ) (X.diagram.Chain 2 ℤ (i + 1))) :=
    (Submodule.Quotient.mk_eq_zero _).1 hq
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  rw [← LinearMap.comp_apply, F.comm]
  have e := Submodule.mem_map_of_mem (f := F.toFun (i + 1)) h
  rw [Submodule.map_smul''] at e
  exact Submodule.smul_mono le_rfl le_top e

variable (k : Type) [Field k]

/-- A foam map on the class of a reduced cycle. -/
theorem bidegreeMap_mk {i j : ℤ} (q : reducedCycles X i j) (q' : reducedCycles Y i (j + d))
    (x : X.diagram.Chain 2 ℤ i) (hx : q.1 = Submodule.Quotient.mk x)
    (hx' : q'.1 = Submodule.Quotient.mk (F.toFun i x)) :
    F.bidegreeMap k i j (Submodule.Quotient.mk ⟨1 ⊗ₜ q.1, FlatClasses.tmul_mem q.2 1⟩) =
      Submodule.Quotient.mk ⟨1 ⊗ₜ q'.1, FlatClasses.tmul_mem q'.2 1⟩ := by
  obtain ⟨_, hq⟩ := q
  obtain ⟨_, hq'⟩ := q'
  subst hx hx'
  rfl

variable [CharZero k]

/-- Torsion is zero over a field of characteristic zero. -/
theorem one_tmul_eq_of_smul_sub {H : Type*} [AddCommGroup H] [Module ℤ H] (hm : m ≠ 0) {u v : H}
    (h : m • (u - v) = 0) : (1 : k) ⊗ₜ[ℤ] u = 1 ⊗ₜ v := by
  rw [← sub_eq_zero, ← TensorProduct.tmul_sub]
  have e : (m : k) • ((1 : k) ⊗ₜ[ℤ] (u - v)) = 0 := by
    rw [Int.cast_smul_eq_zsmul]
    refine (map_zsmul (TensorProduct.mk ℤ k H 1) m (u - v)).symm.trans ?_
    rw [h, map_zero]
  exact (smul_eq_zero.1 e).resolve_left (Int.cast_ne_zero.2 hm)

/-- On classes over a field the map of foams is the sign times that of the cobordism. -/
theorem ActsBy.classEquiv_bidegreeMap (h : ActsBy so S F ε m) (hm : m ≠ 0) (i j : ℤ) :
    Submodule.subtype _ ∘ₗ (classEquiv so k Y i (j + d)).toLinearMap ∘ₗ F.bidegreeMap k i j =
      (ε : ℤ) • ((DrawnRecord.khMap so (mirrorRecord X) (mirrorRecord Y)
        (mirrorCobordism S) i).hom.baseChange k ∘ₗ Submodule.subtype _ ∘ₗ
          (classEquiv so k X i j).toLinearMap) := by
  choose q' x hx hx' using exists_reducedCycles_map (i := i) (j := j) F
  refine FlatClasses.hom_ext (g := reducedMap X i (i + 1)) (P := reducedPart X i j) fun q => ?_
  have e₁ := (congrArg (fun u => (classEquiv so k Y i (j + d) u).1)
    (bidegreeMap_mk k q (q' q) (x q) (hx q) (hx' q))).trans (classEquiv_mk so k Y (q' q))
  have e₂ := one_tmul_eq_of_smul_sub k hm (h i j _ q (q' q) (x q) (hx q) (hx' q))
  have e₃ := congrArg (fun u => (ε : ℤ) • (DrawnRecord.khMap so (mirrorRecord X) (mirrorRecord Y)
    (mirrorCobordism S) i).hom.baseChange k u) (classEquiv_mk so k X q)
  refine (e₁.trans e₂).trans (Eq.trans ?_ e₃.symm)
  exact map_zsmul (TensorProduct.mk ℤ k (khTotal so (mirrorRecord Y).diagram i) 1) (ε : ℤ) _

variable (so) in
/-- **Maps of foams that agree with a cobordism** act by the map of its mirror image, up to one
sign. -/
theorem exists_sign_reading (hF : Agrees S F) :
    ∃ ε : ℤˣ, ∀ (p q : ℤ × ℤ) (x : KhR.part 2 k X.diagram p) (y : KhR.part 2 k Y.diagram q),
      y.1 = F.homologyMap k x.1 →
      DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (mirrorRecord Y).diagram h) q.1
          (reading so k Y q y).1 =
        (ε : ℤ) • DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (mirrorRecord Y).diagram h) p.1
          ((DrawnRecord.khMap so (mirrorRecord X) (mirrorRecord Y) (mirrorCobordism S)
            p.1).hom.baseChange k (reading so k X p x).1) := by
  obtain ⟨ε, m, hm, h⟩ := exists_actsBy (so := so) hF
  refine ⟨ε, fun p q x y hxy => ?_⟩
  obtain ⟨_, ξ, rfl⟩ := x
  obtain ⟨_, η, rfl⟩ := y
  rw [reading_eq_of_lof so k _ ξ rfl, reading_eq_of_lof so k _ η rfl]
  let G := KhR.lift (N := 2) (D := Y.diagram) fun i j =>
    DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (mirrorRecord Y).diagram h) i ∘ₗ
      Submodule.subtype _ ∘ₗ (classEquiv so k Y i j).toLinearMap
  have hG : ∀ i j η, G (KhR.of 2 k Y.diagram i j η) =
      DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (mirrorRecord Y).diagram h) i
        (classEquiv so k Y i j η).1 := fun i j η => KhR.lift_of _ i j η
  have e := LinearMap.congr_fun (h.classEquiv_bidegreeMap k hm p.1 p.2) ξ
  refine (hG q.1 q.2 η).symm.trans ((congrArg G (hxy.trans (F.homologyMap_of p.1 p.2 ξ))).trans
    ((hG p.1 (p.2 + d) (F.bidegreeMap k p.1 p.2 ξ)).trans ?_))
  refine (congrArg (DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (mirrorRecord Y).diagram h) p.1)
    e).trans ?_
  exact map_zsmul (DirectSum.lof k ℤ (fun h => k ⊗[ℤ] khTotal so (mirrorRecord Y).diagram h) p.1)
    (ε : ℤ) _

end KhRTwo

end
