import Canon.Bridge.Proofs.DerivedGeometry.ConnectiveComplexes.Colimits
import Canon.Bridge.Proofs.DerivedGeometry.ModuleComplexCoproducts
import Canon.Bridge.Proofs.DerivedGeometry.ModuleCompact
import Canon.Bridge.Proofs.DerivedGeometry.ModulePresentable
import Canon.DerivedGeometry.DG.CoherentModules
import Canon.Lemmas.DerivedGeometry.ConnectiveComplexes.Pushforward
import Canon.Lemmas.DerivedGeometry.DGModule.ShiftDetection
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# The connective complexes are presentable

The connective complexes are closed under small colimits among all complexes, and the shifts of
the ground ring by natural numbers are compact there and detect equivalences: a map of connective
complexes is a quasi-isomorphism as soon as it is bijective on homology in degrees at least zero.
So the connective complexes are presentable (Lurie, *Higher algebra*, Proposition 1.4.4.13).

## Main results

* `DerivedGeometry.detectsInvertible_connective_unitShifts`.
* `DerivedGeometry.isPresentable_underlying_connectiveVectProj`.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry

variable (k : Type u) [Field k] [CharZero k]

/-- The shifts of the ground ring by natural numbers among the connective modules. -/
abbrev connectiveUnitShifts :
    Set ((InfinityCat.fullSubcomplex (moduleCategory (groundSemifree k))
      (connectiveModuleObjects (groundSemifree k)) : SSet.{u + 1}) _⦋0⦌) :=
  {x | ∃ n : ℕ, x.1 = moduleObject (groundSemifree k)
    ((SemifreeModule.unit (groundSemifree k).1.obj).shift n)}

variable {k}

omit [CharZero k] in
/-- A shift of the ground ring by a natural number is connective. -/
theorem moduleObject_shift_mem_connectiveModuleObjects (n : ℕ) :
    moduleObject (groundSemifree k) ((SemifreeModule.unit (groundSemifree k).1.obj).shift n) ∈
      connectiveModuleObjects (groundSemifree k) := fun a i hi =>
  (forall_tupleOf_iff _ i).2 (by
    rw [moduleOf_moduleObject]
    exact homologyVanishes_of_degree_nonneg _
      (fun p => by rw [SemifreeModule.degree_unitShift]; exact Int.natCast_nonneg n) hi) a

variable (k)

/-- **The shifts of the ground ring by natural numbers detect equivalences of connective
complexes.** -/
theorem detectsInvertible_connective_unitShifts :
    DetectsInvertible (connectiveUnitShifts k) := by
  let R := groundSemifree k
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_moduleCategory R
  have := InfinityCat.quasicategory_fullSubcomplex (X := moduleCategory R)
    (connectiveModuleObjects (groundSemifree k))
  let ι := (InfinityCat.fullSubcomplex (moduleCategory R) (connectiveModuleObjects R)).ι
  rintro ⟨a, ha⟩ ⟨b, hb⟩ e he
  obtain ⟨P, rfl⟩ := exists_eq_moduleObject a
  obtain ⟨Q, rfl⟩ := exists_eq_moduleObject b
  obtain ⟨c, hc⟩ := exists_chainMapEdge_eq (e.map ι)
  obtain ⟨g, rfl⟩ := exists_homCycleOfHom_eq c
  have hQ : ∀ i : ℤ, i < 0 → Q.toDGModule.HomologyVanishes i := fun i hi => by
    have h := (forall_tupleOf_iff _ i).1 fun x =>
      (vertex_mem_fullSubcomplex_iff (P := connectiveModuleObjects R) _).1 hb x i hi
    rwa [moduleOf_moduleObject] at h
  have hP : ∀ i : ℤ, i < 0 → P.toDGModule.HomologyVanishes i := fun i hi => by
    have h := (forall_tupleOf_iff _ i).1 fun x =>
      (vertex_mem_fullSubcomplex_iff (P := connectiveModuleObjects R) _).1 ha x i hi
    rwa [moduleOf_moduleObject] at h
  have hq : DGModule.quasiIsomorphisms R.1.obj g := fun n => by
    rcases lt_or_ge n 0 with hn | hn
    · exact ⟨fun y hy => ⟨0, zero_mem _, by
        rw [map_zero, zero_sub]; exact neg_mem (hQ n hn hy)⟩, fun x hx _ => hP n hn hx⟩
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    let s : (InfinityCat.fullSubcomplex (moduleCategory R) (connectiveModuleObjects R) :
        SSet.{u + 1}) _⦋0⦌ :=
      ⟨_, (vertex_mem_fullSubcomplex_iff _).2 (moduleObject_shift_mem_connectiveModuleObjects m)⟩
    have hs := he s ⟨m, rfl⟩
    let ψ := Truncated.mapHomotopyCategory ((truncation 2).map ι)
    have := faithful_mapHomotopyCategory_ι (connectiveModuleObjects (groundSemifree k))
    refine homology_bijective_of_unitShift g (fun f => ?_) fun a₁ a₂ h => ?_
    · obtain ⟨f₀, rfl⟩ := exists_map_ι_eq (x := s) (y := ⟨moduleObject R Q, hb⟩) f
      obtain ⟨f', hf'⟩ := exists_lift_of_solvesBoxes e hs f₀
      refine ⟨f'.map ι, ?_⟩
      rw [← hc]
      exact (ψ.map_comp _ _).symm.trans (congrArg ψ.map hf')
    · obtain ⟨b₁, rfl⟩ := exists_map_ι_eq (x := s) (y := ⟨moduleObject R P, ha⟩) a₁
      obtain ⟨b₂, rfl⟩ := exists_map_ι_eq (x := s) (y := ⟨moduleObject R P, ha⟩) a₂
      rw [← hc] at h
      refine congrArg ψ.map (edgeClass_eq_of_solvesBoxes e hs b₁ b₂ (ψ.map_injective ?_))
      exact ((ψ.map_comp (edgeClass b₁) (edgeClass e)).trans h).trans
        (ψ.map_comp (edgeClass b₂) (edgeClass e)).symm
  have hinv : InfinityCat.IsInvertibleEdge (e.map ι) := hc ▸ isInvertibleEdge_chainMapEdge hq
  exact InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' e.edge) rfl
    (isInvertibleEdge_fullSubcomplex e.edge
      (InfinityCat.isInvertibleEdge_of_edge_eq (f := e.map ι) rfl hinv))

/-- **The connective complexes are presentable.** -/
theorem isPresentable_underlying_connectiveVectProj :
    ∃ h : Quasicategory (underlying (connectiveVectProj k) : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (underlying (connectiveVectProj k) : SSet.{u + 1}) h := by
  let R := groundSemifree k
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have := quasicategory_moduleCategory R
  have := quasicategory_connectiveComplexes k
  have := InfinityCat.quasicategory_fullSubcomplex (X := moduleCategory R)
    (connectiveModuleObjects (groundSemifree k))
  have hC := fun K hK p => moduleCategory_exists_isColimitCocone R K hK p
  have hQ := isClosedUnderSmallColimits_connective (k := k) R
  have hloc := exists_small_homSpace_fullSubcomplex (P := connectiveModuleObjects R)
    (exists_small_homSpace_moduleCategory R)
  have hcoc : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (p : K ⟶ (InfinityCat.fullSubcomplex (moduleCategory R) (connectiveModuleObjects R) :
        SSet.{u + 1})),
        ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := fun K hK p =>
    let ⟨c, hc, _⟩ := hQ.exists_isColimitCocone hC K hK p
    ⟨c, hc⟩
  have : Small.{u} (connectiveUnitShifts k) :=
    small_of_injective (β := ℕ) (f := fun x => x.2.choose) fun x y h => Subtype.ext (Subtype.ext
      (x.2.choose_spec.trans ((congrArg (fun n : ℕ => moduleObject R
        ((SemifreeModule.unit R.1.obj).shift n)) h).trans y.2.choose_spec.symm)))
  have hG₀ : ∀ g ∈ connectiveUnitShifts k,
      SSet.IsCardinalCompact.{u} Cardinal.aleph0.{u} g := fun g ⟨n, hn⟩ =>
    hQ.isCardinalCompact hC g (hn ▸ isCardinalCompact_shift_unit R n)
  obtain ⟨G, hGsmall, -, hG, -, hgen⟩ := exists_filteredGenerators hcoc hloc
    Cardinal.isRegular_aleph0 _ hG₀ (detectsInvertible_connective_unitShifts k)
  obtain ⟨e, -⟩ := exists_iso_connectiveComplexes k
  refine ⟨quasicategory_connectiveComplexes k, (isPresentable_iff_of_trivialFibration (π := e.hom)
    fun _ _ _ _ => inferInstance).2 ⟨hcoc, hloc, _, G, Cardinal.isRegular_aleph0, hGsmall, hG,
      fun x => ?_⟩⟩
  obtain ⟨K, hK, h, hfil, hh, hk⟩ := hgen x
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨K, hK, ι₀ ≫ h, c, hfil, hk, hh.sset, ha⟩

end DerivedGeometry
