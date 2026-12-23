import Canon.Bridge.Proofs.DerivedGeometry.CoherentStable
import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleZero
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.Lemmas.DerivedGeometry.IndProper.ValueTransport
import Canon.Lemmas.DerivedGeometry.QCohModel
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.DerivedGeometry.SheafValues
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Locality
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.CompactObjects.StableHomotopy
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant

/-!
# Evaluations at the members of a finite affine cover detect zero sheaves

When dg algebras model animated algebras, each affine open has a dg point over a point initial in
it, so a quasi-compact derived scheme has finitely many dg points at affine opens that map to all
points with values in fields.  A sheaf acyclic at these dg points is acyclic at every point of
their opens, as homology of a base change of an acyclic module vanishes, hence everywhere by
Zariski locality, hence is zero.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.4, 1.1.

## Main results

* `DerivedGeometry.Prestack.exists_dgPoints_cover`: the dg points.
* `DerivedGeometry.Prestack.isZero_of_isZero_evaluation`: they detect zero objects.
-/

universe w u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Z : Prestack k}

/-- An affine open point has a dg point over an equivalent point, again initial in its open. -/
theorem exists_dgPoint_isAffineOpenPoint (hT : InfinityCat.IsEquivalence (toAnimated k))
    {x : Z.points _⦋0⦌} (hx : IsAffineOpenPoint Z x) :
    ∃ y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌,
      IsAffineOpenPoint Z y.1.1 ∧ Nonempty (Edge y.1.1 x) ∧ Nonempty (Edge x y.1.1) := by
  obtain ⟨-, hX, G, -, H, h₀, h₁, hH⟩ := isEquivalence_dgPoints_fst hT Z
  suffices h : ∀ (z : Z.points _⦋0⦌) (c : Z.points _⦋1⦌), Z.points.IsInvertibleEdge c →
      Z.points.δ 1 c = z → Z.points.δ 0 c = x →
        IsAffineOpenPoint Z z ∧ Nonempty (Edge z x) ∧ Nonempty (Edge x z) by
    refine ⟨G.app _ x, h _ _ ((isInvertibleEdge_iff_edge _).1 (hH x)) ?_ ?_⟩
    · exact (δ_one_component H x).trans
        (congrArg (fun f : Z.points ⟶ Z.points => f.app _ x) h₀)
    · exact (δ_zero_component H x).trans
        (congrArg (fun f : Z.points ⟶ Z.points => f.app _ x) h₁)
  intro z c hc hz hxc
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge (Edge.mk c hz hxc)).2 hc).nonempty_invStruct
  obtain ⟨P, hP, hmem, hinit⟩ := hx
  refine ⟨⟨P, hP, ?_⟩, ⟨Edge.mk c hz hxc⟩, ⟨I.inv⟩⟩
  have hxP : x ∈ P := (vertex_mem_fullSubcomplex_iff _).1 hmem
  have hzP : z ∈ P := hP.mem_of_edge I.inv hxP
  refine ⟨(vertex_mem_fullSubcomplex_iff _).2 hzP, ?_⟩
  have : Quasicategory (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1}) :=
    quasicategory_fullSubcomplex P
  let e : Edge (X := (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1})) ⟨x, hmem⟩
      ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hzP⟩ :=
    Edge.mk ⟨I.inv.edge, mem_fullSubcomplex_of_edge I.inv hxP hzP⟩
      (Subtype.ext I.inv.src_eq) (Subtype.ext I.inv.tgt_eq)
  have he : InfinityCat.IsInvertibleEdge e :=
    isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl (isInvertibleEdge_fullSubcomplex e.edge
      (isInvertibleEdge_of_edge_eq (f := I.inv) rfl
        ⟨Edge.mk c hz hxc, Edge.mk c hz hxc, ⟨I.invHomId⟩, ⟨I.homInvId⟩⟩))
  obtain ⟨J⟩ := he.nonempty_invStruct
  exact hinit.of_invStruct J

/-- A finite affine open cover gives finitely many dg points at affine opens with a map to each
point with values in a field. -/
theorem exists_dgPoints_cover (hT : InfinityCat.IsEquivalence (toAnimated k))
    (h : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Z.proj) :
    ∃ (n : ℕ) (y : Fin n → (dgPoints Z : SSet.{u + 1}) _⦋0⦌),
      (∀ i, IsAffineOpenPoint Z (y i).1.1) ∧
        ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
          ∃ i, Nonempty (Edge (y i).1.1 x) := by
  obtain ⟨n, P, hP, hcov⟩ := h
  choose a ha using fun i => (hP i).2
  choose y hy hya using fun i =>
    exists_dgPoint_isAffineOpenPoint hT ⟨P i, (hP i).1, (a i).2, ha i⟩
  refine ⟨n, y, hy, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hcov x hx
  obtain ⟨⟨e₁⟩, -⟩ := hya i
  obtain ⟨e₂⟩ := (ha i).nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hi⟩
  obtain ⟨-, hX, -⟩ := isEquivalence_dgPoints_fst hT Z
  obtain ⟨e, -⟩ := InfinityCat.exists_compStruct e₁
    (e₂.map (InfinityCat.fullSubcomplex Z.points (P i)).ι)
  exact ⟨i, ⟨e⟩⟩

section

variable [Algebra ℚ k] {κ : Type w} {y : κ → (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hy : ∀ i, IsAffineOpenPoint Z (y i).1.1)
  (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
    ∃ i, Nonempty (Edge (y i).1.1 x))

include hT hy hcov

/-- A sheaf acyclic at the dg points of a cover is acyclic at every dg point. -/
theorem homologyVanishes_of_acyclic_cover (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ i a n, ((valueTuple Z F (y i)).obj a).toDGModule.HomologyVanishes n)
    (n : ℤ) (z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌) :
    ∀ a, ((valueTuple Z F z).obj a).toDGModule.HomologyVanishes n := by
  choose P hP hmem hinit using hy
  refine homologyVanishes_of_cover hP (fun x hx => ?_) F n ?_ z
  · obtain ⟨i, ⟨e⟩⟩ := hcov x hx
    exact ⟨i, (hP i).mem_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 (hmem i))⟩
  rintro w ⟨i, hw⟩
  obtain ⟨hm, hs⟩ := isStronglyInitial_dgPoints_of_open hT (hP i) (hmem i) (hinit i)
  obtain ⟨e⟩ := hs.nonempty_edge ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hw⟩
  let e' : Edge (y i) w := e.map (InfinityCat.fullSubcomplex (dgPoints Z : SSet.{u + 1}) _).ι
  obtain ⟨R, S, φ, hφ⟩ := exists_eq_algebraEdge ((dgPoints.algebra Z).app _ e'.edge)
  have hR : (dgPoints.algebra Z).app _ (y i) = algebraVertex R := by
    have h := SSet.δ_naturality_apply (dgPoints.algebra Z) (n := 0) 1 e'.edge
    rwa [e'.src_eq, hφ, (algebraEdge φ).src_eq] at h
  obtain ⟨M, hM⟩ := exists_valueTuple_eq F hR
  have hv : ∀ m, M.toDGModule.HomologyVanishes m := fun m => by
    have h' := fun a => h i a m
    rw [hM] at h'
    exact h' (⟨0, Nat.one_pos⟩ : Fin 1)
  have := forall_homologyVanishes_valueTuple_of_edge F φ hφ
    ((congrArg (valueTuple Z F) e'.src_eq).trans hM) hv n
  rwa [e'.tgt_eq] at this

end

section

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k}
  [Preadditive (hoFunctor.obj (QCoh Z : SSet.{u + 1}))]
  {κ : Type w} {y : κ → (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
  [∀ i, Preadditive (hoFunctor.obj
    (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}))]

/-- **The evaluations at the dg points of a cover detect zero sheaves.** -/
theorem isZero_of_isZero_evaluation (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hy : ∀ i, IsAffineOpenPoint Z (y i).1.1)
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      ∃ i, Nonempty (Edge (y i).1.1 x))
    (X : hoFunctor.obj (QCoh Z : SSet.{u + 1}))
    (hX : ∀ i, IsZero ((hoFunctor.map (underlyingEvaluation Z (y i))).toFunctor.obj X)) :
    IsZero X := by
  have := quasicategory_dgAlgebra k
  obtain ⟨hS, -, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Z
  have := hS.quasicategory
  obtain ⟨(F : (QCoh Z : SSet.{u + 1}) _⦋0⦌), rfl⟩ := Truncated.HomotopyCategory.mk_surjective X
  have hvan : ∀ i a n, ((valueTuple Z F (y i)).obj a).toDGModule.HomologyVanishes n := by
    intro i a n
    obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Z).app _ (y i) = algebraVertex R :=
      ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
    have : Quasicategory
        (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}) :=
      hR ▸ quasicategory_moduleCategory R
    obtain ⟨z, hz⟩ : ∃ z, IsZeroVertex
        (underlying (modProj ((dgPoints.algebra Z).app _ (y i))) : SSet.{u + 1}) z :=
      hR ▸ (isStableCategory_moduleCategory R).exists_zero
    obtain ⟨e⟩ : Nonempty (hoObj ((underlyingEvaluation Z (y i)).app _ F) ≅ hoObj z) :=
      ⟨(hX i).iso (isZero_hoObj_of_isHomInitial hz.1)⟩
    exact forall_tupleOf_of_retract ⟨e.hom, e.inv, e.hom_inv_id⟩ (fun M => M.HomologyVanishes n)
      (fun g h hg hN => hN.of_maps g h hg)
      (fun a => (homologyVanishes_and_isCoherent_of_isZeroVertex hz).1 a n) a
  have hall := homologyVanishes_of_acyclic_cover hT hy hcov F hvan
  refine isZero_hoObj_of_isHomInitial (IsStronglyInitial.isHomInitial ?_)
  let K : SSet.{u + 1} := (∂Δ[0] : SSet.{u + 1})
  have hK : ∀ n, IsEmpty (K.obj n) := fun n => ⟨fun x => x.2 fun j =>
    ⟨0, Subsingleton.elim (α := Fin 1) _ _⟩⟩
  refine (isColimitCocone_iff_isStronglyInitial_of_isEmpty (SSet.const F : K ⊗ Δ[1] ⟶ _) F).1
    ((hdet K (fun n => inferInstance) _ F (comp_const _ _)).2 fun w => ?_)
  refine (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2 ?_
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra Z).app _ w = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have key : ∀ {v : (DGAlgebra k) _⦋0⦌} (x : (underlying (modProj v) : SSet.{u + 1}) _⦋0⦌),
      v = algebraVertex R → (∀ n a, ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes n) →
        IsStronglyInitial x := by
    rintro v x rfl h
    have := quasicategory_moduleCategory R
    exact isStronglyInitial_of_isHomInitial ((isZeroVertex_moduleCategory_iff x).2 fun n =>
      (forall_tupleOf_iff x n).1 (h n)).1
  exact key _ hR fun n => hall n w

end

end DerivedGeometry.Prestack

end
