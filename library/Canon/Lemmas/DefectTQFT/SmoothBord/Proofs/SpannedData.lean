/-
The defect data spanned by an orbifold datum are those of the source.
-/
import Canon.Lemmas.DefectTQFT.Bord.ManifoldData.Isomorphisms
import Canon.Lemmas.DefectTQFT.Orbifold.Compatibility
import Canon.Lemmas.DefectTQFT.Orbifold.RestrictedData
import Canon.Lemmas.DefectTQFT.SmoothBord.CommonLabels
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.DualTriangulation
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.DualUnique

/-!
# The defect data spanned by an orbifold datum

The labels of an orbifold datum and the spheres around them are defect data. These spheres are the
duals of the boundaries of simplices, as complexes and as manifolds with smooth strata. So in every
dimension the data spanned by an orbifold datum are the same for both kinds of spheres.

## Main definition

* `DefectTQFT.OrbifoldDatum.restrictedLabels`: the labels in the data that they span.

## Main results

* `DefectTQFT.OrbifoldLabels.HasLowerSpheres.isTriangulationOf`
* `DefectTQFT.OrbifoldDatum.existsUnique_isTriangulationOf`
-/

open CategoryTheory MonoidalCategory OrientedStratified
open FurtherTheory.PointDefects (mk_eq_mk_tailSphere_iff raise reverse_raise tail)

noncomputable section

universe u w

namespace DefectTQFT

open StratifiedComplex

/-- If the spheres that `D` and `F` assign to a point label with the sign `1` are duals of the
boundary of a simplex, then the first triangulate the second, for both signs. -/
theorem exists_isDecoratedTriangulation_of_isDual {n : ℕ} {D : DefectData.{u} (n + 1)}
    {F : (adjacencyLevel.{u} (n + 1)).Maps D.Label} {x : D.Label 0} {s : ℤˣ}
    {a : ∀ i : Fin (n + 1), D.Label i.succ}
    (hD : Class.mk (raise (boundaryDual s a 0)) = D.adjacency 0 x 1)
    (hF : (F.2.1 x 1).IsDual s a 1) (ε : ℤˣ) :
    ∃ (P : StratifiedComplex (tail D).Label 0)
      (M : modelledSpheres ((adjacencyLevel n).models F.1)) (h : P.Space ≃ₜ UnitSphere n),
      Class.mk (raise P) = D.adjacency 0 x ε ∧ Quot.mk _ M = F.2.1 x ε ∧
        P.IsDecoratedTriangulation M.1 h := by
  obtain ⟨p, hp, hm, hc, hε⟩ := hF
  obtain ⟨h, hh⟩ := exists_isDecoratedTriangulation_boundaryDual s a hp (one_mul (s ^ (n + 1)) ▸ hε)
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨_, ⟨_, hm⟩, h, hD, hc, hh⟩
  · obtain ⟨S, T, hS, hT, hST⟩ := F.2.2 x
    obtain ⟨k, hk⟩ := (SphereClass.mk_eq_mk_iff.1 (hc.trans hS.symm)).rev.trans hST
    exact ⟨_, T, _, (congrArg Class.mk reverse_raise.symm).trans
      ((congrArg Class.reverse hD).trans (D.adjacency_neg 0 x).symm), hT,
        hh.reverse.trans_isIsoAt hk⟩

/-- Data whose spheres are duals of boundaries of simplices triangulate the adjacency maps whose
spheres are these duals, if there is one label in each dimension. -/
theorem HasDualSpheres.isTriangulationOf {s : ℤˣ} : ∀ {n : ℕ} {D : DefectData.{u} n}
    {F : (adjacencyLevel.{u} n).Maps D.Label} {a : ∀ i, D.Label i}, HasDualSpheres s n F a →
    (∀ i : Fin n, D.adjacency i (a i.castSucc) 1 = Class.mk (boundaryDual s a (i + 1))) →
    (∀ i (x : D.Label i), x = a i) → D.IsTriangulationOf F
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, D, F, a, hF, hD, ha => by
    refine ⟨hF.1.isTriangulationOf (D := tail D) (a := fun i => a i.succ)
      (fun i => ((mk_eq_mk_tailSphere_iff D).2 ((congrArg Class.mk
        (raise_boundaryDual s a (i + 1))).trans (hD i.succ).symm)).symm) (fun i => ha i.succ),
      fun x ε => ?_⟩
    obtain rfl := ha 0 x
    exact exists_isDecoratedTriangulation_of_isDual
      ((congrArg Class.mk (raise_boundaryDual s a 0)).trans (hD 0).symm) hF.2 ε

variable {m : ℕ} {D : DefectData.{u} (m + 1)}

/-- The labels `A` as labels of duals with smooth strata. -/
def OrbifoldLabels.toDualLabels (A : OrbifoldLabels D) : DualLabels D.Label :=
  ⟨A.label, A.pos, A.neg⟩

/-- Labels that are compatible with the data `D` and with the adjacency maps `F`, and exhaust the
label sets: the data triangulate the adjacency maps. -/
theorem OrbifoldLabels.HasLowerSpheres.isTriangulationOf {A : OrbifoldLabels D}
    (hA : A.HasLowerSpheres) {F : (adjacencyLevel.{u} (m + 1)).Maps D.Label}
    (hF : A.toDualLabels.IsCompatible F) (h1 : ∀ i (x : D.Label i.succ), x = A.label i)
    (h0 : ∀ x, x = A.pos ∨ x = A.neg) : D.IsTriangulationOf F := by
  have hr {p i : ℕ} (hp : i + p = m + 1 + 1) :
      Class.mk (raise (boundaryDual ((-1) ^ m) A.label i)) = Class.mk (A.lowerSphere p i) := by
    rw [A.lowerSphere_eq_boundaryDual hp, pow_add _ m 2, Int.units_sq, mul_one]
    exact congrArg _ (raise_boundaryDual _ (Fin.cons A.pos A.label) i)
  have hr0 := hr (p := m + 1 + 1) (i := 0) (Nat.zero_add _)
  refine ⟨hF.1.isTriangulationOf (D := tail D) (fun i => ((mk_eq_mk_tailSphere_iff D).2
    ((hr (i := i + 1) (p := m + 1 - i) (by omega)).trans
      (hA.adjacency_label i.castSucc (by simp)).symm)).symm) h1,
    fun x ε => exists_isDecoratedTriangulation_of_isDual (s := (-1) ^ m) (a := A.label) ?_ ?_ ε⟩
  · rcases h0 x with rfl | rfl
    · exact hr0.trans (hA.adjacency_pos (Nat.succ_pos m)).symm
    · obtain ⟨P, hP⟩ := (D.adjacency 0 A.neg 1).exists_rep
      have h := (D.adjacency_neg 0 A.neg).symm.trans (hA.adjacency_neg (Nat.succ_pos m))
      rw [← hP] at h ⊢
      exact hr0.trans (class_mk_eq_mk_iff.2 (class_mk_eq_mk_iff.1 h.symm :
        Equivalent (A.lowerSphere (m + 1 + 1) 0).reverse P.reverse).of_reverse)
  · rcases h0 x with rfl | rfl
    · exact hF.2.1
    · have h := hF.2.2.of_isReverse (F.2.2 A.neg).symm
      rwa [neg_neg] at h

namespace OrbifoldDatum

variable {k : Type w} [Field k] {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]
  (A : OrbifoldDatum Z)

/-- The labels of an orbifold datum as labels of the data that they span. -/
def restrictedLabels : OrbifoldLabels A.restrictedData :=
  .mk (fun j => ⟨A.toOrbifoldLabels.label j, .inr (.inr ⟨j, rfl⟩)⟩)
    ⟨A.toOrbifoldLabels.pos, .inl rfl⟩ ⟨A.toOrbifoldLabels.neg, .inr (.inl rfl)⟩

theorem mapLabel_lowerSphere {p i : ℕ} (hp : i + p = m + 1 + 1) :
    (A.toOrbifoldLabels.lowerSphere p i).mapLabel A.toOrbifoldLabels.toUsed =
      A.restrictedLabels.lowerSphere p i := by
  rw [OrbifoldLabels.lowerSphere_eq_boundaryDual _ hp]
  refine (boundaryDual_mapLabel _ _ _ _).trans (Eq.trans ?_
    (A.restrictedLabels.lowerSphere_eq_boundaryDual hp).symm)
  congr 1
  funext j
  cases j using Fin.cases with
  | zero => exact Subtype.ext (A.toOrbifoldLabels.val_toUsed (.inl rfl))
  | succ j => exact Subtype.ext (A.toOrbifoldLabels.val_toUsed (.inr (.inr ⟨j, rfl⟩)))

/-- The labels of an orbifold datum are compatible with the data that they span. -/
theorem hasLowerSpheres_restrictedLabels : A.restrictedLabels.HasLowerSpheres := by
  have h := A.toOrbifoldLabels.hasLowerSpheres_iff.2 A.isModelledAt
  have key {i : Fin (m + 1)} {y : A.toOrbifoldLabels.UsedLabel i.castSucc} {ε : ℤˣ}
      {S : StratifiedComplex D.Label (i + 1)} (hS : D.adjacency i y.1 ε = Class.mk S) :
      A.restrictedData.adjacency i y ε = Class.mk (S.mapLabel A.toOrbifoldLabels.toUsed) :=
    congrArg (Quot.map (mapLabel A.toOrbifoldLabels.toUsed)
      fun _ _ h => h.mapLabel A.toOrbifoldLabels.toUsed) hS
  refine ⟨fun j hj => ?_, fun h0 => ?_, fun h0 => ?_⟩
  · exact (key (h.adjacency_label j hj)).trans
      (congrArg Class.mk (A.mapLabel_lowerSphere (by simp; omega)))
  · exact (key (h.adjacency_pos h0)).trans (congrArg Class.mk (A.mapLabel_lowerSphere (by simp)))
  · exact (key (h.adjacency_neg h0)).trans (congrArg Class.mk
      ((StratifiedComplex.reverse_mapLabel _ _).trans
        (congrArg _ (A.mapLabel_lowerSphere (by simp)))))

/-- **The data spanned by an orbifold datum are those of the source**, in every dimension. The
labels of the datum, with the spheres around them, are compatible with exactly one system of
adjacency maps into the decorated spheres with smooth strata, and their spheres triangulate those of
this system. -/
theorem existsUnique_isTriangulationOf :
    ∃! F : (adjacencyLevel.{u} (m + 1)).Maps A.restrictedData.Label,
      A.restrictedLabels.toDualLabels.IsCompatible F ∧ A.restrictedData.IsTriangulationOf F := by
  have h1 (i : Fin (m + 1)) (x : A.restrictedData.Label i.succ) :
      x = A.restrictedLabels.label i := by
    obtain ⟨x, hx | hx | ⟨j, hx⟩⟩ := x
    · exact absurd (congrArg Sigma.fst hx) (Fin.succ_ne_zero i)
    · exact absurd (congrArg Sigma.fst hx) (Fin.succ_ne_zero i)
    · obtain rfl := Fin.succ_injective _ (congrArg Sigma.fst hx)
      exact Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 hx).2)
  have h0 (x : A.restrictedData.Label 0) :
      x = A.restrictedLabels.pos ∨ x = A.restrictedLabels.neg := by
    obtain ⟨x, hx | hx | ⟨j, hx⟩⟩ := x
    · exact .inl (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 hx).2))
    · exact .inr (Subtype.ext (eq_of_heq (Sigma.mk.inj_iff.1 hx).2))
    · exact absurd (congrArg Sigma.fst hx).symm (Fin.succ_ne_zero j)
  obtain ⟨F, hF⟩ := A.restrictedLabels.toDualLabels.exists_isCompatible
  exact ⟨F, ⟨hF, A.hasLowerSpheres_restrictedLabels.isTriangulationOf hF h1 h0⟩,
    fun F' hF' => hF'.1.unique h1 h0 hF⟩

end OrbifoldDatum

end DefectTQFT

end
