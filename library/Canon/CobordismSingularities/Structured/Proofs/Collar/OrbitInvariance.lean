import Canon.CobordismProgram.Descent.Proofs.Fibre
import Canon.CobordismLow.Structured.Proofs.Local.Basic
import Canon.CobordismLow.Structured.Proofs.Mapping.OrbitFunctoriality
import Canon.Lemmas.CobordismLow.Equivariant.SingularOrbits

/-!
# Orbits of free actions are invariant under weak equivalences

Let a simplicial group `G` that is a Kan complex act freely on a simplicial set `P`.  The
projection onto the orbits is a Kan fibration, and an equivariant map `v : S ⟶ P` is its base
change along the map of orbits of `v`.  When `P` is a Kan complex and `v` a weak homotopy
equivalence, so is the map of orbits: an anodyne extension followed by a fibration factors it, the
base change of the fibration lifts against boundaries, and so does the fibration itself as every
simplex of the orbits comes from `P`.  Hence the map of the orbits of pairs of an equivariant map
of diagrams and of `v` is local when the map of diagrams is.

## Main results

* `CobordismSingularities.Collar.fibration_orbitProj`: the projection is a Kan fibration.
* `CobordismSingularities.Collar.isWeakEquivalence_orbitMap`: the map of orbits is a weak homotopy
  equivalence.
* `CobordismSingularities.Collar.isLocal_pairOrbitMap`: the map of orbits of pairs is local.
* `CobordismSingularities.Collar.isLocal_pairOrbitMap_extSing`: the case of a map into the
  simplices of a principal bundle.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
  HomotopicalAlgebra HigherCat
open scoped SSet.modelCategoryQuillen
open SSet (baseChange.complex baseChange.map)
open CobordismLow (orbitMap app_smulApp)

namespace CobordismSingularities.Collar

variable {G P S : SSet.{u}} [GrpObj G] [ModObj G P] [ModObj G S]

variable (G P) in
/-- The projection onto the orbits. -/
def orbitProj : P ⟶ orbitSSet G P where
  app c := ↾Quot.mk (orbitRel G P c)
  naturality _ _ _ := rfl

/-- Every orbit of a simplex comes from a simplex. -/
theorem exists_comp_orbitProj {n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ orbitSSet G P) :
    ∃ b' : (Δ[n] : SSet.{u}) ⟶ P, b' ≫ orbitProj G P = b := by
  obtain ⟨p, hp⟩ := Quot.exists_rep (SSet.yonedaEquiv b)
  refine ⟨SSet.yonedaEquiv.symm p, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact hp

section Free

variable (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
  Function.Injective fun g : G.obj c => smulApp G P g p)

include hfree

/-- **The projection onto the orbits of a free action of a Kan group is a Kan fibration**: a horn
over an orbit differs from a simplex of it by a horn of the group, which extends. -/
theorem fibration_orbitProj [SSet.KanComplex G] : Fibration (orbitProj G P) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A A' i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  refine ⟨fun {f b} sq => ?_⟩
  obtain ⟨p, hp⟩ := Quot.exists_rep (SSet.yonedaEquiv b)
  have hb : ∀ (c : SimplexCategoryᵒᵖ) (s : (Δ[n + 1] : SSet.{u}).obj c),
      b.app c s = Quot.mk (orbitRel G P c) (P.map (SSet.stdSimplex.objEquiv s).op p) := by
    intro c s
    have h1 : b = SSet.yonedaEquiv.symm (SSet.yonedaEquiv b) :=
      (Equiv.symm_apply_apply _ _).symm
    conv_lhs => rw [h1, ← hp]
    rfl
  have hex : ∀ (c : SimplexCategoryᵒᵖ) (s : (Λ[n + 1, k] : SSet.{u}).obj c), ∃ g : G.obj c,
      smulApp G P g (P.map (SSet.stdSimplex.objEquiv s.1).op p) = f.app c s := fun c s =>
    orbitRel_of_mk_eq ((hb c s.1).symm.trans (congrArg (fun φ => φ.app c s) sq.w).symm)
  choose g hg using hex
  let F : (Λ[n + 1, k] : SSet.{u}) ⟶ G :=
    { app := fun c => ↾fun s => g c s
      naturality := fun c d θ => by
        ext s
        refine hfree d (P.map (SSet.stdSimplex.objEquiv
          ((Λ[n + 1, k] : SSet.{u}).map θ s).1).op p) ((hg d _).trans ?_)
        have e := map_smulApp G P θ (g c s) (P.map (SSet.stdSimplex.objEquiv s.1).op p)
        refine (NatTrans.naturality_apply f θ s).trans ((congrArg (P.map θ) (hg c s)).symm.trans
          (e.trans (congrArg (smulApp G P _) ?_)))
        exact (Functor.map_comp_apply P _ θ p).symm }
  obtain ⟨e, he⟩ := exists_extension_of_anodyneExtensions (SSet.anodyneExtensions.horn_ι k) F
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm (smulApp G P (SSet.yonedaEquiv e) p)
      fac_left := ?_
      fac_right := ?_ }
  · ext c s
    refine (map_smulApp G P _ (SSet.yonedaEquiv e) p).trans ((congrArg
      (fun x => smulApp G P x _) ?_).trans (hg c s))
    have h2 : e.app c s.1 = g c s := congrArg (fun φ => φ.app c s) he
    refine Eq.trans ?_ h2
    conv_rhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv e]
    rfl
  · ext c s
    refine Eq.trans ?_ (hb c s).symm
    exact (Quot.sound ⟨_, (map_smulApp G P _ (SSet.yonedaEquiv e) p).symm⟩).symm

variable (v : S ⟶ P) [IsModHom G v]

/-- An equivariant map into a free simplicial set, into the base change of the projection along
its map of orbits. -/
def toOrbitPullback : S ⟶
    (baseChange.complex (orbitProj G P) (orbitMap (G := G) v) : SSet.{u}) where
  app c := ↾fun s => ⟨(Quot.mk (orbitRel G S c) s, v.app c s), rfl⟩
  naturality c d θ := by
    ext s
    exact Subtype.ext (Prod.ext rfl (congrArg (fun φ => φ s) (v.naturality θ)))

/-- An equivariant map into a free simplicial set is the base change of the projection along its
map of orbits. -/
theorem toOrbitPullback_bijective (c : SimplexCategoryᵒᵖ) :
    Function.Bijective ((toOrbitPullback (G := G) v).app c) := by
  refine ⟨fun s s' h => ?_, fun ⟨⟨x, p⟩, hx⟩ => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj (congrArg Subtype.val h)
    obtain ⟨g, rfl⟩ := orbitRel_of_mk_eq h₁
    have hg : g = oneApp G c := hfree c (v.app c s)
      ((app_smulApp v g s).symm.trans (h₂.symm.trans (oneApp_smulApp G P _).symm))
    rw [hg, oneApp_smulApp]
  · obtain ⟨s, rfl⟩ := Quot.exists_rep x
    obtain ⟨g, hg⟩ := orbitRel_of_mk_eq (show Quot.mk (orbitRel G P c) (v.app c s) =
      Quot.mk (orbitRel G P c) p from hx)
    exact ⟨smulApp G S g s, Subtype.ext (Prod.ext (Quot.sound ⟨g, rfl⟩).symm
      ((app_smulApp v g s).trans hg))⟩

/-- **An equivariant weak homotopy equivalence into a free Kan complex induces a weak homotopy
equivalence of orbits.** -/
theorem isWeakEquivalence_orbitMap [SSet.KanComplex G] [SSet.KanComplex P]
    (hv : IsWeakEquivalence v) : IsWeakEquivalence (orbitMap (G := G) v) := by
  obtain ⟨W, i, q, hiq, hi, hq⟩ :=
    CobordismProgram.exists_anodyne_fibration (orbitMap (G := G) v)
  have := fibration_orbitProj hfree
  let t := orbitProj G P
  have h₁ : IsWeakEquivalence (toOrbitPullback (G := G) v ≫ baseChange.map t i hiq) :=
    (CobordismProgram.Descent.isWeakEquivalence_of_bijective _
      (toOrbitPullback_bijective hfree v)).comp
      (CobordismProgram.Descent.isWeakEquivalence_map_of_anodyne t i hiq hi)
  let q' : (baseChange.complex t q : SSet.{u}) ⟶ P := CobordismProgram.Descent.toBase t q
  have sq := CobordismProgram.Descent.isPullback t q
  have : Fibration q' := fibration_of_isPullback sq
  have : SSet.KanComplex (baseChange.complex t q : SSet.{u}) :=
    CobordismProgram.kanComplex_of_fibration q'
  have hq' : IsWeakEquivalence q' := h₁.of_comp_left
    (show IsWeakEquivalence ((toOrbitPullback (G := G) v ≫ baseChange.map t i hiq) ≫ q')
      from hv)
  have hlift : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι q := by
    intro n
    refine ⟨fun {f b} sqn => ?_⟩
    obtain ⟨b', hb'⟩ := exists_comp_orbitProj b
    have := hasLiftingProperty_of_fibration_of_isWeakEquivalence hq'
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
    have w : f ≫ q = ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫ b') ≫ t := by
      rw [Category.assoc, hb', sqn.w]
    have sq₂ : CommSq (sq.lift f _ w) (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι q' b' :=
      ⟨sq.lift_snd _ _ _⟩
    refine CommSq.HasLift.mk'
      { l := sq₂.lift ≫ CobordismProgram.Descent.toSource t q
        fac_left := ?_
        fac_right := ?_ }
    · rw [← Category.assoc, sq₂.fac_left, sq.lift_fst]
    · rw [Category.assoc, sq.w, ← Category.assoc, sq₂.fac_right, hb']
  have hq₂ : IsWeakEquivalence q := isWeakEquivalence_of_rlp_monomorphisms (by
    rw [SSet.rlp_monomorphisms]
    intro _ _ j hj
    obtain ⟨m⟩ := hj
    exact hlift m)
  rw [← hiq]
  exact (IsWeakEquivalence.of_anodyneExtensions hi).comp hq₂

end Free

section Local

open CobordismLow

variable {N : ℕ} {G : SSet.{0}} [GrpObj G] [SSet.KanComplex G] {F F₁ : Local.Diagram N}
  {S P : SSet.{0}} [∀ d, ModObj G (F.obj d)] [∀ d d' (f : d ⟶ d'), IsModHom G (F.map f)]
  [∀ d, ModObj G (F₁.obj d)] [∀ d d' (f : d ⟶ d'), IsModHom G (F₁.map f)]
  [ModObj G S] [ModObj G P] (t : F ⟶ F₁) (v : S ⟶ P) [∀ d, IsModHom G (t.app d)]
  [IsModHom G v]
  (hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : P.obj c),
    Function.Injective fun g : G.obj c => smulApp G P g p)

include hfree

/-- **The map of orbits of pairs is local** when the map of diagrams is and the map of spaces is
a weak homotopy equivalence into a free Kan complex with a Kan complex of orbits. -/
theorem isLocal_pairOrbitMap [SSet.KanComplex P] [SSet.KanComplex (orbitSSet G P)]
    (ht : Local.IsLocal t) (hv : IsWeakEquivalence v) :
    Local.IsLocal (PairOrbit.map (G := G) t v) := fun C hC =>
  PairOrbit.isWeakEquivalence_precomp_map t v _ hfree hC.kan (ht C hC)
    (isWeakEquivalence_orbitMap hfree v hv)

end Local

section Principal

open CobordismLow

variable {N : ℕ} {Γ Q B : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [TopologicalSpace Q] [TopologicalSpace B] [MulAction Γ Q] [ContinuousSMul Γ Q] {π : Q → B}
  {F F₁ : Local.Diagram N} {S : SSet.{0}}
  [∀ d, ModObj (ContinuousMap.yonedaPresheaf extSimplexTop Γ) (F.obj d)]
  [∀ d d' (f : d ⟶ d'), IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop Γ) (F.map f)]
  [∀ d, ModObj (ContinuousMap.yonedaPresheaf extSimplexTop Γ) (F₁.obj d)]
  [∀ d d' (f : d ⟶ d'), IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop Γ) (F₁.map f)]
  [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop Γ) S]
  (t : F ⟶ F₁) (v : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop Q)
  [∀ d, IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop Γ) (t.app d)]
  [IsModHom (ContinuousMap.yonedaPresheaf extSimplexTop Γ) v]

/-- The orbits of the simplices of a principal bundle form a Kan complex. -/
theorem kanComplex_orbitSSet_extSing (h : IsPrincipalBundle Γ π) :
    SSet.KanComplex (orbitSSet (ContinuousMap.yonedaPresheaf extSimplexTop Γ)
      (ContinuousMap.yonedaPresheaf extSimplexTop Q)) := by
  have := isIso_singOrbitMap h
  exact CobordismProgram.kanComplex_of_fibration (singOrbitMap h)

/-- **The map of orbits of pairs into those over a principal bundle is local** when the map of
diagrams is and the map into the simplices of the total space is a weak homotopy equivalence. -/
theorem isLocal_pairOrbitMap_extSing (h : IsPrincipalBundle Γ π) (ht : Local.IsLocal t)
    (hv : IsWeakEquivalence v) :
    Local.IsLocal (PairOrbit.map (G := ContinuousMap.yonedaPresheaf extSimplexTop Γ) t v) :=
  haveI := kanComplex_orbitSSet_extSing h
  isLocal_pairOrbitMap t v (smulApp_extSing_injective h) ht hv

end Principal

end CobordismSingularities.Collar
