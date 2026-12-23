import Canon.AlgebraicGeometry.Adic.AdicSpace
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Order.UpperLowerSetTopology
import Mathlib.Topology.Sheaves.PUnit

noncomputable section

open CategoryTheory Opposite TopologicalSpace Limits Filter Topology AlgebraicGeometry

universe u

/-- A topological ring with `0 = 1` is terminal in `TopCommRingCat`. -/
def isTerminalOfZeroEqOne (R : TopCommRingCat.{u}) (h : (0 : R) = 1) : IsTerminal R :=
  haveI := subsingleton_of_zero_eq_one h
  IsTerminal.ofUniqueHom
    (fun _ => ⟨⟨⟨⟨fun _ => 0, h⟩, fun _ _ => Subsingleton.elim _ _⟩, rfl,
      fun _ _ => Subsingleton.elim _ _⟩, continuous_const⟩)
    (fun _ _ => Subtype.ext (RingHom.ext fun _ => Subsingleton.elim _ _))

/-- A terminal topological ring is the zero ring. -/
theorem subsingleton_of_isTerminal {R : TopCommRingCat.{u}} (h : IsTerminal R) : Subsingleton R :=
  let f := (h.from (TopCommRingCat.of PUnit.{u + 1})).1
  subsingleton_of_zero_eq_one ((map_zero f).symm.trans (map_one f))

/-- The zero Huber pair `(0, 0)` on `PUnit`. -/
def zeroPair : HuberPair PUnit.{u + 1} where
  isHuberRing := ⟨⟨⊤, isOpen_discrete _, ⊥, Submodule.fg_bot, isAdic_iff.2
    ⟨fun _ => isOpen_discrete _, fun s hs => ⟨1, by
      simp only [pow_one, Submodule.bot_coe, Set.singleton_subset_iff]
      exact mem_of_mem_nhds hs⟩⟩⟩⟩
  plus := ⊤
  isRingOfIntegralElements := ⟨isOpen_discrete _,
    isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} _ => ⟨⟨x, trivial⟩, rfl⟩⟩,
    fun _ _ U hU => ⟨{0}, (isOpen_discrete _).mem_nhds rfl, fun v hv _ _ => by
      rw [Set.mem_singleton_iff.1 hv, zero_mul]; exact mem_of_mem_nhds hU⟩⟩

/-- `Spa` of the zero pair is empty: the zero ring carries no valuation. -/
instance : IsEmpty (Spa zeroPair.{u}) :=
  ⟨fun x => @ValuativeRel.not_vle_one_zero _ _ x.1
    ((@ValuativeRel.vle_total _ _ x.1 0 0).elim id id)⟩

/-- Every `𝒪(W)` over a Huber pair on the zero ring is the zero ring. -/
theorem zero_eq_one_structureSections (P : HuberPair PUnit.{u + 1}) (W : Set (Spa P)) :
    (0 : Spa.structureSections P W) = 1 :=
  Subtype.ext (funext fun p => (map_zero p.1.toCompletedRing).symm.trans (map_one _))

/-- Degenerate: the zero Huber pair is sheafy (`Spa` is empty and `𝒪(∅) = 0`).
Catalogue: nt-def-sheafy-huber-pair. -/
theorem HuberPair.isSheafy_zeroPair : zeroPair.{u}.IsSheafy :=
  TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete
    (Subsingleton.elim (α := TopologicalSpace (Spa zeroPair.{u})) _ _) _
    (isTerminalOfZeroEqOne _ (zero_eq_one_structureSections _ _))

/-- Characterisation: over the empty open a sheafy pair has `𝒪_X(∅) = 0` (sheaf condition for the
empty cover, on `𝒪_X` itself).
Catalogue: nt-def-sheafy-huber-pair. -/
theorem HuberPair.IsSheafy.subsingleton_structureSections_bot {A : Type u} [CommRing A]
    [TopologicalSpace A] {P : HuberPair A} (h : P.IsSheafy) :
    Subsingleton (Spa.structureSections P ((⊥ : Opens (Spa P)) : Set (Spa P))) :=
  subsingleton_of_isTerminal (TopCat.Sheaf.isTerminalOfEmpty ⟨Spa.structurePresheaf P, h⟩)

/-- A commutative ring with the discrete topology, as a topological ring. -/
def TopCommRingCat.discrete : CommRingCat.{u} ⥤ TopCommRingCat.{u} where
  obj A :=
    letI : TopologicalSpace A := ⊥
    haveI : DiscreteTopology A := ⟨rfl⟩
    TopCommRingCat.of A
  map f := ⟨f.hom, continuous_bot⟩

/-- The discrete topology is left adjoint to forgetting the topology of a topological ring. -/
def TopCommRingCat.discreteAdjunction :
    TopCommRingCat.discrete.{u} ⊣ forget₂ TopCommRingCat CommRingCat :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := CommRingCat.ofHom f.1
          invFun g := ⟨g.hom, continuous_bot⟩
          left_inv _ := rfl
          right_inv _ := rfl }
      homEquiv_naturality_left_symm _ _ := rfl
      homEquiv_naturality_right _ _ := rfl }

/-- Forgetting the topology of topological rings preserves limits (it is a right adjoint). -/
instance : PreservesLimitsOfSize.{u, u} (forget₂ TopCommRingCat.{u} CommRingCat.{u}) :=
  TopCommRingCat.discreteAdjunction.rightAdjoint_preservesLimits

/-- Characterisation: for a sheafy pair, `𝒪_X` is in particular a sheaf of rings (forget the
topologies). Non-sheafy Huber pairs exist (Buzzard–Verberkmoes, Mihara), so this fails for
`IsSheafy := True`.
Catalogue: nt-def-sheafy-huber-pair. -/
theorem HuberPair.IsSheafy.isSheaf_forget {A : Type u} [CommRing A] [TopologicalSpace A]
    {P : HuberPair A} (h : P.IsSheafy) :
    TopCat.Presheaf.IsSheaf (Spa.structurePresheaf P ⋙ forget₂ TopCommRingCat CommRingCat) :=
  Presheaf.isSheaf_comp_of_isSheaf _ _ _ h

/-- Characterisation: a compact Hausdorff space is taut.
Catalogue: nt-def-taut-adic-space. -/
theorem TautSpace.of_compactSpace_t2Space (X : Type*) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] : TautSpace X where
  isCompact_closure _ _ := isClosed_closure.isCompact

/-- Non-instance: `ℕ` with the lower-set topology (opens `{0, …, n}` and `ℕ`) is not taut: `{0}` is
a quasicompact open whose closure `ℕ` is not quasicompact.
Catalogue: nt-def-taut-adic-space. -/
theorem not_tautSpace_withLowerSet_nat : ¬ TautSpace (Topology.WithLowerSet ℕ) := by
  intro h
  let z : Topology.WithLowerSet ℕ := Topology.WithLowerSet.toLowerSet 0
  have hopen : IsOpen ({z} : Set (Topology.WithLowerSet ℕ)) :=
    Topology.IsLowerSet.isOpen_iff_isLowerSet.2 fun b c hcb hb => by
      rw [Set.mem_singleton_iff] at hb ⊢
      subst hb
      exact Nat.le_zero.1 hcb
  have hcl : closure ({z} : Set (Topology.WithLowerSet ℕ)) = Set.univ := by
    refine Set.eq_univ_of_forall fun b => mem_closure_iff.2 fun o ho hb => ⟨z, ?_, rfl⟩
    exact Topology.IsLowerSet.isOpen_iff_isLowerSet.1 ho (Nat.zero_le _) hb
  have hc := h.isCompact_closure hopen (Set.finite_singleton z).isCompact
  rw [hcl] at hc
  obtain ⟨n, hn⟩ := hc.elim_directed_cover
    (fun n : ℕ => Set.Iic (Topology.WithLowerSet.toLowerSet n))
    (fun n => Topology.IsLowerSet.isOpen_iff_isLowerSet.2 (isLowerSet_Iic _))
    (fun b _ => Set.mem_iUnion.2 ⟨Topology.WithLowerSet.ofLowerSet b,
      Set.mem_Iic.2 (le_of_eq (Topology.WithLowerSet.toLowerSet_ofLowerSet b).symm)⟩)
    (fun i j => ⟨max i j, Set.Iic_subset_Iic.2 (le_max_left i j),
      Set.Iic_subset_Iic.2 (le_max_right i j)⟩)
  have h' : Topology.WithLowerSet.toLowerSet (n + 1) ≤ Topology.WithLowerSet.toLowerSet n :=
    hn (Set.mem_univ _)
  exact Nat.not_succ_le_self n h'

/-- Every quasicompact quasiseparated space is taut: closures are closed in a compact space.
Catalogue: nt-def-taut-adic-space. -/
theorem TautSpace.of_compactSpace_quasiSeparatedSpace (X : Type*) [TopologicalSpace X]
    [CompactSpace X] [QuasiSeparatedSpace X] : TautSpace X where
  isCompact_closure _ _ := isClosed_closure.isCompact

/-- The spectral space `Spec ℤ` (quasicompact and quasiseparated, not Hausdorff) is taut
(Huber, *Étale cohomology*, §5.1: quasicompact quasiseparated spaces are taut).
Catalogue: nt-def-taut-adic-space. -/
theorem tautSpace_primeSpectrum_int : TautSpace (PrimeSpectrum ℤ) :=
  TautSpace.of_compactSpace_quasiSeparatedSpace _

