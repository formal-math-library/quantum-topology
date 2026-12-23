import Canon.DerivedGeometry.AffineOpenCover
import Canon.DerivedGeometry.QuasiSmooth.Basic
import Canon.Lemmas.DerivedGeometry.AnimatedDG.Conservative
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleInvariance
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Mathlib.RingTheory.FiniteType

/-!
# The algebras of the charts of a derived scheme

The animated algebra of the point of a chart is that of its semifree algebra, so the finiteness
and truncatedness conditions of a derived scheme are conditions on the homology of these
algebras.  When dg algebras model animated algebras every affine open is equivalent to a chart.

## Main results

* `DerivedGeometry.Prestack.AffineChart.finiteType_zeroHomology`;
* `DerivedGeometry.Prestack.AffineChart.isTruncated_zero_iff`;
* `DerivedGeometry.Prestack.exists_chart_of_isAffineOpenPoint`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace animatedAlgebras

/-- The homotopy groups of a face vanish with those of the simplex. -/
theorem subsingleton_homotopyGroup_map_iff (n : ℕ) {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m')
    (σ : (animatedAlgebras k).obj m) (l : Fin (m'.unop.len + 1)) :
    Subsingleton (homotopyGroup n ((animatedAlgebras k).map θ σ) l) ↔
      Subsingleton (homotopyGroup n σ (θ.unop.toOrderHom l)) := by
  obtain ⟨a, b, -, he⟩ := exists_iso_map θ σ n
  let f := ((sphereEvaluation n ((animatedAlgebras k).map θ σ)).app l).hom
  let g := ((sphereEvaluation n σ).app (θ.unop.toOrderHom l)).hom
  have hfg : ∀ x, (a.app l).hom.hom (f x) = g ((b.app l).hom.hom x) :=
    fun x => congrArg (fun t => (t.app l).hom x) he
  have ha := ConcreteCategory.bijective_of_isIso (a.app l).hom
  have hb := ConcreteCategory.bijective_of_isIso (b.app l).hom
  show Subsingleton (RingHom.ker f) ↔ Subsingleton (RingHom.ker g)
  simp only [Submodule.subsingleton_iff_eq_bot, ← RingHom.injective_iff_ker_eq_bot]
  refine ⟨fun h x y e => ?_, fun h x y e => hb.1 (h ?_)⟩
  · obtain ⟨x, rfl⟩ := hb.2 x
    obtain ⟨y, rfl⟩ := hb.2 y
    exact congrArg _ (h (ha.1 ((hfg x).trans (e.trans (hfg y).symm))))
  · exact ((hfg x).symm.trans (congrArg _ e)).trans (hfg y)

/-- Truncatedness passes along invertible edges. -/
theorem isTruncated_iff_of_isInvertibleEdge {d : ℕ}
    {v w : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge v w)
    (he : IsInvertibleEdge e) : IsTruncated d v ↔ IsTruncated d w := by
  refine forall₂_congr fun n _ => ?_
  have hv := subsingleton_homotopyGroup_map_iff n (SimplexCategory.δ (1 : Fin 2)).op e.edge 0
  have hw := subsingleton_homotopyGroup_map_iff n (SimplexCategory.δ (0 : Fin 2)).op e.edge 0
  rw [show (animatedAlgebras k).map (SimplexCategory.δ (1 : Fin 2)).op e.edge = v from e.src_eq]
    at hv
  rw [show (animatedAlgebras k).map (SimplexCategory.δ (0 : Fin 2)).op e.edge = w from e.tgt_eq]
    at hw
  exact hv.trans ((Equiv.ofBijective _
    (bijective_homotopyGroupMap_of_isInvertibleEdge n e he rfl
      (Fin.zero_le 1))).subsingleton_congr.trans
      hw.symm)

end animatedAlgebras

namespace Prestack

variable {Z : Prestack k}

/-- The animated algebra of the point of a chart is that of its semifree algebra. -/
theorem AffineChart.proj_eq (y : AffineChart Z) :
    Z.proj.app _ y.1.1.1 = (toAnimated k).app _ ((dgPoints.algebra Z).app _ y.1) :=
  y.1.2

variable [Algebra ℚ k]

/-- On a derived scheme almost of finite type the functions on a chart are an algebra of finite
type. -/
theorem AffineChart.finiteType_zeroHomology
    (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
    (y : AffineChart Z) : Algebra.FiniteType k y.algebra.1.zeroHomology := by
  have h := hfin _ y.2
  rw [y.proj_eq] at h
  exact Algebra.FiniteType.equiv h.1
    (zeroHomologyEquiv ((dgPoints.algebra Z).app _ y.1) (0 : Fin 1)).symm

/-- The algebra of a chart is discrete exactly when it has no homology outside degree zero. -/
theorem AffineChart.isTruncated_zero_iff (y : AffineChart Z) :
    animatedAlgebras.IsTruncated 0 (Z.proj.app _ y.1.1.1) ↔
      ∀ n : ℤ, n ≠ 0 → (DGModule.self y.algebra.1.obj).HomologyVanishes n := by
  rw [y.proj_eq]
  let σ := (dgPoints.algebra Z).app _ y.1
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree y.algebra.2
  refine ⟨fun h n hn x hx => ?_, fun h n hn => ?_⟩
  · rcases lt_or_gt_of_ne hn with hneg | hpos
    · obtain rfl : x = 0 := G.eq_zero_of_neg hneg hx.1
      exact zero_mem _
    · obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, (Int.toNat_of_nonneg hpos.le).symm⟩
      have := h N (by exact_mod_cast hpos)
      have h0 := (homotopyGroupEquiv σ (0 : Fin 1) N).subsingleton_congr.2 this
      exact (CommDGAlgCat.toHomologyModule_eq_zero_iff
        ⟨x, hx⟩).1 (@Subsingleton.elim _ h0 _ _)
  · refine (homotopyGroupEquiv σ (0 : Fin 1) n).subsingleton_congr.1
      (subsingleton_of_forall_eq 0 fun c => ?_)
    obtain ⟨c, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ c
    exact (CommDGAlgCat.toHomologyModule_eq_zero_iff c).2
      (h n (by exact_mod_cast (show n ≠ 0 by omega)) c.2)

variable (hT : IsEquivalence (toAnimated k))

omit [Algebra ℚ k] in
include hT in
/-- When dg algebras model animated algebras every affine open is equivalent to a chart. -/
theorem exists_chart_of_isAffineOpenPoint {x : Z.points _⦋0⦌} (hx : IsAffineOpenPoint Z x) :
    ∃ (y : AffineChart Z) (e : SSet.Edge x y.1.1.1), IsInvertibleEdge e := by
  obtain ⟨-, hX, G, -, H, h₀, h₁, hH⟩ := isEquivalence_dgPoints_fst hT Z
  obtain ⟨I⟩ := (isInvertibleEdge_iff_edge _).1 (hH x)
  have hs := (δ_zero_component H x).trans
    (congrArg (fun f : Z.points ⟶ Z.points => f.app _ x) h₁)
  have ht := (δ_one_component H x).trans
    (congrArg (fun f : Z.points ⟶ Z.points => f.app _ x) h₀)
  let w := G.app _ x
  let e : SSet.Edge x w.1.1 := SSet.Edge.mk I.inv.edge (I.inv.src_eq.trans hs)
    (I.inv.tgt_eq.trans ht)
  have he : IsInvertibleEdge e := isInvertibleEdge_of_edge_eq (f := I.inv) rfl
    ⟨_, _, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩
  obtain ⟨P, hP, hxP, hinit⟩ := hx
  have hxP' : x ∈ P := (vertex_mem_fullSubcomplex_iff x).1 hxP
  obtain ⟨W, hW⟩ := hP x
  have hW' : ∀ p, p ∈ W := fun p => (hW x (SSet.Edge.id x)).1 hxP'
    ⟨p, by
      rw [pointMap, SSet.Edge.map_id]
      erw [nerve.homEquiv_id]
      rfl⟩
  have hwP : w.1.1 ∈ P := (hW _ e).2 fun p _ => hW' p
  let e' : (fullSubcomplex Z.points P : SSet.{u + 1}) _⦋1⦌ :=
    ⟨e.edge, mem_fullSubcomplex_of_edge e hxP' hwP⟩
  obtain ⟨J⟩ := (isInvertibleEdge_fullSubcomplex e'
    (isInvertibleEdge_of_edge_eq (f := e) rfl he)).nonempty_invStruct
  refine ⟨⟨w, P, hP, (vertex_mem_fullSubcomplex_iff _).2 hwP, ?_⟩, e, he⟩
  exact (congrArg IsStronglyInitial (Subtype.ext e.tgt_eq)).mp
    (IsStronglyInitial.of_invStruct ((congrArg IsStronglyInitial
      (Subtype.ext e.src_eq)).mpr hinit) J)

end Prestack

end DerivedGeometry
