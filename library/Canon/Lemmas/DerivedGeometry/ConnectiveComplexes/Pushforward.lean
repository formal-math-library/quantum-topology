import Canon.DerivedGeometry.ConnectiveComplexes
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.FreeModels
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyHomology
import Canon.Lemmas.DerivedGeometry.DGModule.LocalisationModulePowers
import Canon.Lemmas.InfinityCat.CoCartesianTargets
import Canon.Lemmas.InfinityCat.FullSubfamily

/-!
# The tensor product of connective complexes is connective

Over a field a connective complex is quasi-isomorphic to one free on generators of degree at least
zero, so a connective tuple is equivalent to one of those; its transport along a map of pointed
finite sets consists of complexes with generators in degree at least zero.  So the connective
tuples are closed under the ends of coCartesian edges of `Vect`.

## Main results

* `DerivedGeometry.isPushforwardClosed_connectiveVect`.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet MonoidalCategory
  CartesianMonoidalCategory InfinityCat Limits

namespace DerivedGeometry

/-- Objects of a product are isomorphic when their components are joined by invertible edges. -/
theorem nonempty_iso_of_forall_map {ι : Type*} {B : SSet.{u}} {Z : ι → SSet.{u}} [HasProduct Z]
    (F : ∀ i, B ⟶ Z i) [IsIso (Pi.lift F)] {x y : B _⦋0⦌}
    (e : ∀ i, Edge ((F i).app _ x) ((F i).app _ y)) (he : ∀ i, InfinityCat.IsInvertibleEdge (e i))
    [Quasicategory B] : Nonempty (hoObj x ≅ hoObj y) := by
  let Ψ := asIso (Pi.lift F)
  have hπ : ∀ i z, (Pi.π Z i).app (op ⦋0⦌) (Ψ.hom.app _ z) = (F i).app _ z := fun i z =>
    congrArg (fun φ => φ.app (op ⦋0⦌) z) (Pi.lift_π F i)
  let γ : Edge (Ψ.hom.app _ x) (Ψ.hom.app _ y) := Edge.mk
    (SSet.yonedaEquiv (Pi.lift fun i => SSet.yonedaEquiv.symm (e i).edge))
    (pi_obj_ext _ _ _ fun i => by
      rw [δ_naturality_apply, ← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply, hπ]
      exact (e i).src_eq)
    (pi_obj_ext _ _ _ fun i => by
      rw [δ_naturality_apply, ← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply, hπ]
      exact (e i).tgt_eq)
  have hγ : InfinityCat.IsInvertibleEdge γ := isInvertibleEdge_pi γ fun i => by
    refine InfinityCat.isInvertibleEdge_of_edge_eq ?_ (he i)
    change _ = (Pi.π Z i).app _ (SSet.yonedaEquiv _)
    rw [← SSet.yonedaEquiv_comp, Pi.lift_π, Equiv.apply_symm_apply]
  let ε : Edge x y :=
    (γ.map Ψ.inv).ofEq (Ψ.hom_inv_id_app_apply _ x) (Ψ.hom_inv_id_app_apply _ y)
  obtain ⟨I⟩ := (InfinityCat.isInvertibleEdge_of_edge_eq (f := γ.map Ψ.inv) (f' := ε) rfl
    (hγ.map Ψ.inv)).nonempty_invStruct
  have : IsIso (Truncated.HomotopyCategory.homMk ε.toTruncated) := isIso_homMk_of_invStruct I
  exact ⟨@asIso _ _ _ _ _ this⟩

variable {k : Type u} [Field k]

/-- A complex with generators in degree at least zero has no homology in negative degrees. -/
theorem homologyVanishes_of_degree_nonneg (Q : SemifreeModule (groundSemifree k).1.obj)
    (hQ : ∀ p, 0 ≤ Q.degree p) {i : ℤ} (hi : i < 0) : Q.toDGModule.HomologyVanishes i :=
  fun x hx => by
    have hx0 : x = 0 := Finsupp.ext fun p =>
      eq_zero_of_mem_groundDeg k (n := i - Q.degree p) (by have := hQ p; omega) (hx.1 p)
    rw [hx0]
    exact zero_mem _

/-- A tuple of complexes with generators in degree at least zero has a coCartesian edge over each
map of pointed sets to one of the same kind. -/
theorem exists_coCartesian_edge_nonneg [CharZero k] {n m : ℕ}
    (f : Edge (NFin.pt.{u + 1} n) (NFin.pt m))
    (X : Fin n → SemifreeModule (groundSemifree k).1.obj) (hX : ∀ a p, 0 ≤ (X a).degree p) :
    ∃ E : (Vect k : SSet.{u + 1}) _⦋1⦌,
      ((Vect k : SSet.{u + 1}).δ 1 E).1 = tupleVertex (tupleOn (groundSemifree k) n X) ∧
      (vectProj k).app _ E = f.edge ∧ IsCoCartesianEdge (vectProj k) E ∧
      ∀ a, ∀ i : ℤ, i < 0 →
        ((tupleOf ((Vect k : SSet.{u + 1}).δ 0 E).1).obj a).toDGModule.HomologyVanishes i := by
  let R := groundSemifree k
  let α : FinPtd.of.{u + 1} n ⟶ FinPtd.of.{u + 1} m := nerve.homEquiv f
  obtain ⟨φ₀, e, hG, hH, hGe, hHe, he⟩ := exists_strictlyCoCartesian_transportTuple
    (tupleOn R n X : (moduleTuples k).Obj) R (FinPtd.of.{u + 1} m) (𝟙 _) α
  let F := (CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌) (ComposableArrows.mk₁ e)
  have hGe' : (CoherentNerve.underlying (moduleTuplesToAlgebras k)).map e = 𝟙 _ :=
    (Category.comp_id _).symm.trans hGe
  have hFalg : (moduleFamilyToAlgebra k).app _ F = (DGAlgebra k).σ 0 (algebraVertex R) := by
    refine (congrArg (fun ψ : nerve (moduleTuples k).Obj ⟶ DGAlgebra k =>
      ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ e))
        (CoherentNerve.ofNerve_comp_mapOfEnriched (moduleTuplesToAlgebras k))).trans ?_
    refine Eq.trans (congrArg ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋1⦌)) ?_)
      (σ_naturality_apply (CoherentNerve.ofNerve (semifreeAlgebras k).Obj) (0 : Fin 1)
        (nerveEquiv.symm (show (semifreeAlgebras k).Obj from R)))
    refine Eq.trans ?_ (nerve.σ_zero_nerveEquiv_symm (show (semifreeAlgebras k).Obj from R)).symm
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact hGe'.trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  let E : (Vect k : SSet.{u + 1}) _⦋1⦌ :=
    ⟨F, (Subcomplex.mem_ofSimplex_obj_iff (algebraVertex R) _).2
      ⟨SimplexCategory.σ 0, hFalg.symm⟩⟩
  refine ⟨E, ?_, ?_, ?_, fun a i hi => ?_⟩
  · refine (NatTrans.naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj)
      (SimplexCategory.δ (1 : Fin 2)).op (ComposableArrows.mk₁ e)).symm.trans ?_
    exact congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋0⦌))
      (ComposableArrows.ext₀ rfl)
  · refine (CoherentNerve.toNerveApp_ofOrderFunctor _ 1 _).trans ?_
    refine Eq.trans ?_ (congrArg Edge.edge (nerve.homEquiv.symm_apply_apply f))
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact ((Category.comp_id _).symm.trans hHe).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact IsCoCartesianEdge.of_isPullback (Prestack.isPullback_mod (algebraVertex R))
      (CoherentNerve.isCoCartesianEdge_pairing.{u, u + 1} (moduleTuplesToAlgebras k)
        (moduleTuplesToFinPtd k) (isConstantOnEdges_moduleTuplesToFinPtd k) (moduleFamilyProj k)
        (moduleFamilyProj_app k) fibration_moduleTuplesToAlgebras_map e he)
  · exact homologyVanishes_of_degree_nonneg
      (semifreeTensor φ₀.hom (tupleOn R n X).obj (Koszul.fibre α a))
      (fun p => (Finset.sum_nonneg fun (b : ↥(Koszul.fibre α a)) (_ : b ∈ Finset.univ) =>
        hX b.1 (p b) :)) hi

variable [CharZero k]

/-- The edge of a quasi-isomorphism of semifree modules is invertible. -/
theorem isInvertibleEdge_chainMapEdge {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {P Q : SemifreeModule R.1.obj} {g : P.toDGModule ⟶ Q.toDGModule}
    (hg : DGModule.quasiIsomorphisms R.1.obj g) :
    InfinityCat.IsInvertibleEdge (chainMapEdge (R := R) (DGModule.homCycleOfHom g)) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  exact InfinityCat.isInvertibleEdge_of_edge_eq
    (show ((SSet.Edge.mk' _).map (toModuleCategory R)).edge = _ from toModuleCategory_edge g)
    (InfinityCat.IsInvertibleEdge.map (invertsEdge_of_moduleQuasiIsos (R := R)
      (f := moduleHom (M := (P : (semifreeModules R).Obj)) (N := Q) g)
      ((moduleQuasiIsos_moduleHom_iff g).2 hg)) (toModuleCategory R))

omit [CharZero k] in
/-- The members of a tuple over the ground ring are those of its modules. -/
theorem tupleOf_fibre_pt {n : ℕ}
    (x : (fibre (vectProj k) (NFin.pt.{u + 1} n) : SSet.{u + 1}) _⦋0⦌) :
    tupleOf x.1.1 = tupleOn (groundSemifree k) n
      fun i => moduleOf (groundSemifree k) ((memberMap (groundSemifree k) n i).app _ x) := by
  have h : ∀ i, moduleOf (groundSemifree k) ((memberMap (groundSemifree k) n i).app _ x) =
      ((show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
        (tuplesOver (groundSemifree k) n).Obj from
          (tupleNerveIso (groundSemifree k) n).inv.app _ x).obj ⟨⟨0⟩⟩) i := fun i => by
    simp only [memberMap, NatTrans.comp_app_apply, moduleOf, Iso.hom_inv_id_app_apply]
    rfl
  simp only [h]
  conv_lhs => rw [← Iso.inv_hom_id_app_apply (tupleNerveIso (groundSemifree k) n) (op ⦋0⦌) x]
  rfl

/-- A connective tuple over `n` points is equivalent to a tuple of complexes with generators in
degree at least zero. -/
theorem exists_nonneg_iso {n : ℕ}
    (x : (fibre (vectProj k) (NFin.pt.{u + 1} n) : SSet.{u + 1}) _⦋0⦌)
    (hx : ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf x.1.1).obj a).toDGModule.HomologyVanishes i) :
    ∃ (X : Fin n → SemifreeModule (groundSemifree k).1.obj)
      (x' : (fibre (vectProj k) (NFin.pt.{u + 1} n) : SSet.{u + 1}) _⦋0⦌),
      (∀ a p, 0 ≤ (X a).degree p) ∧ x'.1.1 = tupleVertex (tupleOn (groundSemifree k) n X) ∧
        Nonempty (hoObj x' ≅ hoObj x) := by
  let R := groundSemifree k
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_moduleCategory R
  have hT := tupleOf_fibre_pt x
  choose ι deg r hr hdeg using fun a : Fin n =>
    exists_free_quasiIso (moduleOf R ((memberMap R n a).app _ x)).toDGModule
  let X : Fin n → SemifreeModule R.1.obj := fun a => SemifreeModule.free R.1.obj (deg a)
  have hX : ∀ a p, 0 ≤ (X a).degree p := fun a p => not_lt.1 fun h => hdeg a p
    (by rw [hT] at hx; exact hx a _ h)
  let x' : (fibre (vectProj k) (NFin.pt.{u + 1} n) : SSet.{u + 1}) _⦋0⦌ :=
    (tupleNerveIso R n).hom.app _ (CoherentNerve.vertexOf (show (tuplesOver R n).Obj from X))
  have hmem : ∀ a, (memberMap R n a).app _ x' = moduleObject R (X a) := fun a => by
    rw [← toModuleCategory_vertexOf]
    change (moduleNerveIso R).hom.app _ ((CoherentNerve.mapOfEnriched (memberFunctor R n a)).app _
      ((tupleNerveIso R n).inv.app _ ((tupleNerveIso R n).hom.app _ _))) = _
    rw [Iso.hom_inv_id_app_apply]
    refine congrArg ((moduleNerveIso R).hom.app _) ?_
    exact eq_vertexOf_semifreeModules R _
  have hobj : ∀ z, moduleObject R (moduleOf R z) = z := fun z => by
    rw [← toModuleCategory_vertexOf]
    exact (congrArg ((moduleNerveIso R).hom.app _) (eq_vertexOf_semifreeModules R _).symm).trans
      (Iso.inv_hom_id_app_apply _ _ _)
  let comp : ∀ a, Edge ((memberMap R n a).app _ x') ((memberMap R n a).app _ x) := fun a =>
    (chainMapEdge (R := R) (DGModule.homCycleOfHom (r a))).ofEq (hmem a).symm (hobj _)
  have hcomp : ∀ a, InfinityCat.IsInvertibleEdge (comp a) := fun a =>
    InfinityCat.isInvertibleEdge_of_edge_eq (f := chainMapEdge (R := R)
      (DGModule.homCycleOfHom (r a))) rfl (isInvertibleEdge_chainMapEdge (hr a))
  have := isIso_pi_lift_memberMap R n
  have := (isSymmetricMonoidal_modProj R).isCoCartesianFibration.1
  have : Quasicategory (fibre (vectProj k) (NFin.pt.{u + 1} n) : SSet.{u + 1}) :=
    quasicategory_fibre _ _
  exact ⟨X, x', hX, rfl, nonempty_iso_of_forall_map (memberMap R n) comp hcomp⟩

/-- **The connective tuples are closed under the ends of coCartesian edges.** -/
theorem isPushforwardClosed_connectiveVect :
    IsPushforwardClosed (vectProj k)
      {x | ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf x.1).obj a).toDGModule.HomologyVanishes i} := by
  intro e he hsrc
  let R := groundSemifree k
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have hp : IsCoCartesianFibration (vectProj k) :=
    (isSymmetricMonoidal_modProj R).isCoCartesianFibration
  have : Quasicategory (NFin.{u + 1}) := inferInstanceAs (Quasicategory (nerve _))
  let X : SSet.{u + 1} := Vect k
  obtain ⟨n, hn⟩ : ∃ n, (vectProj k).app _ (X.δ 1 e) = NFin.pt n :=
    ⟨_, nerveEquiv.injective rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, (vectProj k).app _ (X.δ 0 e) = NFin.pt m :=
    ⟨_, nerveEquiv.injective rfl⟩
  let f : Edge (NFin.pt.{u + 1} n) (NFin.pt m) := Edge.mk ((vectProj k).app _ e)
    ((SSet.δ_naturality_apply (vectProj k) 1 e).symm.trans hn)
    ((SSet.δ_naturality_apply (vectProj k) 0 e).symm.trans hm)
  let x : (fibre (vectProj k) (NFin.pt.{u + 1} n) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨X.δ 1 e, (vertex_mem_fibre_iff _ _ _).2 hn⟩
  let y : (fibre (vectProj k) (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨X.δ 0 e, (vertex_mem_fibre_iff _ _ _).2 hm⟩
  obtain ⟨T, x', hT, hx', ⟨i⟩⟩ := exists_nonneg_iso x hsrc
  obtain ⟨E, hE₁, hEf, hE, hvan⟩ := exists_coCartesian_edge_nonneg f T hT
  replace hE₁ : X.δ 1 E = x'.1 := Subtype.ext (hE₁.trans hx'.symm)
  have hE₀ : (vectProj k).app _ (X.δ 0 E) = NFin.pt m :=
    ((SSet.δ_naturality_apply (vectProj k) 0 E).trans (congrArg _ hEf)).trans f.tgt_eq
  let y' : (fibre (vectProj k) (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨X.δ 0 E, (vertex_mem_fibre_iff _ _ _).2 hE₀⟩
  -- both ends are values of a transport
  obtain ⟨F, h, hh, h₀, h₁⟩ := hp.exists_isAssociatedFunctor f
  have hval : ∀ (z : (fibre (vectProj k) (NFin.pt.{u + 1} n) : SSet.{u + 1}) _⦋0⦌) (d : X _⦋1⦌)
      (w : (fibre (vectProj k) (NFin.pt.{u + 1} m) : SSet.{u + 1}) _⦋0⦌),
      IsCoCartesianEdge (vectProj k) d → (vectProj k).app _ d = f.edge → X.δ 1 d = z.1 →
        X.δ 0 d = w.1 → Nonempty (hoObj w ≅ hoObj (F.app _ z)) := by
    intro z d w hd hdf hd₁ hd₀
    refine hp.nonempty_iso_of_isCoCartesianEdge hd (hh.2 z) ?_ ?_ hd₀ ?_
    · rw [hdf, ← SSet.yonedaEquiv_comp, Category.assoc, hh.1, lift_snd_assoc, Category.id_comp,
        Equiv.apply_symm_apply]
    · rw [hd₁, δ_one_component, h₀]
      rfl
    · rw [δ_zero_component, h₁]
      rfl
  obtain ⟨i₁⟩ := hval x e y he rfl rfl rfl
  obtain ⟨i₂⟩ := hval x' E y' hE hEf hE₁ rfl
  let j : hoObj y ≅ hoObj y' :=
    i₁ ≪≫ ((Truncated.mapHomotopyCategory ((truncation 2).map F)).mapIso i.symm) ≪≫ i₂.symm
  have hy' := tupleOf_fibre_pt y'
  have hy := tupleOf_fibre_pt y
  intro a l hl
  change ((tupleOf y.1.1).obj a).toDGModule.HomologyVanishes l
  have hyl : ∀ b, (moduleOf R ((memberMap R m b).app _ y')).toDGModule.HomologyVanishes l :=
    fun b => by
      have := hvan
      change ∀ a, ∀ i : ℤ, i < 0 → ((tupleOf y'.1.1).obj a).toDGModule.HomologyVanishes i at this
      rw [hy'] at this
      exact this b l hl
  revert a
  rw [hy]
  intro b
  obtain ⟨g, g', hgg⟩ := exists_maps_of_retract (Retract.ofIso
    ((Truncated.mapHomotopyCategory ((truncation 2).map (memberMap R m b))).mapIso j))
  exact (hyl b).of_maps g g' hgg

end DerivedGeometry
