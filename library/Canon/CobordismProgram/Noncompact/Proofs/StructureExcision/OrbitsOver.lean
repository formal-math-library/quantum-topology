import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsOverLocal

/-!
# Orbits of a diagram and points over a part of the base

Let the simplices of the orthogonal group act on a diagram `F` and let `π : P → X` be invariant.
The orbits of a simplex of `F` and a simplex of `P` over a subcomplex of the simplices of `X`
form a subdiagram of all orbits.  For a principal bundle an inclusion of subcomplexes which is a
weak homotopy equivalence into a Kan complex gives a local inclusion of these subdiagrams, as it
does for the framed bordisms.

## Main definitions

* `CobordismProgram.orbitsOver F π R`: the orbits over `R`.

## Main results

* `CobordismProgram.orbitsOver_sup`, `orbitsOver_inf`, `orbitsOver_iSup`, `orbitsOver_top`.
* `CobordismProgram.isLocal_orbitsOver`: locality of inclusions.
* `CobordismProgram.isLocal_orbitsOver_cover`, `isLocal_orbitsOver_exhaust`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow

open scoped SSet.modelCategoryQuillen

noncomputable section

namespace CobordismProgram

variable {n : ℕ} (F : Local.Diagram n) {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [∀ d, ModObj (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (F.obj d)]
  [∀ (d d' : Local.Index n) (f : d ⟶ d'),
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (F.map f)]

/-- The orbits of the pairs of a simplex of the diagram and a simplex of `P` over `R`. -/
def orbitsOver (π : C(P, X)) (R : (extComplex X).Subcomplex) :
    Local.Sub (PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) F
      (extComplex P)) :=
  Local.Sub.ofMem
    (fun {d l} z ↦ ∃ (x : (F.obj d).obj l) (u : (extComplex P).obj l),
      z = Quot.mk _ (x, u) ∧ u ∈ (simplicesOver π R).obj l)
    (by
      rintro d l l' f _ ⟨x, u, rfl, hu⟩
      exact ⟨_, _, rfl, (simplicesOver π R).map f hu⟩)
    (by
      rintro d d' a l _ ⟨x, u, rfl, hu⟩
      exact ⟨_, u, rfl, hu⟩)

variable (π : C(P, X))

/-- The orbits over a smaller subcomplex are fewer. -/
theorem orbitsOver_mono {R R' : (extComplex X).Subcomplex} (h : R ≤ R') :
    orbitsOver F π R ≤ orbitsOver F π R' := by
  rintro d l _ ⟨x, u, rfl, hu⟩
  exact ⟨x, u, rfl, h l hu⟩

/-- Every orbit lies over the whole base. -/
theorem orbitsOver_top : orbitsOver F π ⊤ = Local.Sub.full _ := by
  refine le_antisymm (fun _ _ _ _ ↦ trivial) fun d l z _ ↦ ?_
  induction z using Quot.ind with
  | _ w => exact ⟨w.1, w.2, rfl, trivial⟩

/-- The orbits over a union of two subcomplexes. -/
theorem orbitsOver_sup (R R' : (extComplex X).Subcomplex) :
    orbitsOver F π (R ⊔ R') = Local.Sub.union (orbitsOver F π R) (orbitsOver F π R') := by
  refine le_antisymm ?_ ?_
  · rintro d l _ ⟨x, u, rfl, hu | hu⟩
    · exact Or.inl ⟨x, u, rfl, hu⟩
    · exact Or.inr ⟨x, u, rfl, hu⟩
  · exact fun d l z h ↦ h.elim (fun h ↦ orbitsOver_mono F π le_sup_left z h)
      fun h ↦ orbitsOver_mono F π le_sup_right z h

/-- The orbits over the union of a family of subcomplexes. -/
theorem orbitsOver_iSup {ι : Type*} (R : ι → (extComplex X).Subcomplex) :
    orbitsOver F π (⨆ i, R i) = Local.Sub.iUnion fun i ↦ orbitsOver F π (R i) := by
  refine le_antisymm ?_ ?_
  · rintro d l _ ⟨x, u, rfl, hu⟩
    have hu' : π.comp (show C(ExtSimplex l.unop.len, P) from u) ∈ (⨆ i, R i).obj l := hu
    rw [Subfunctor.iSup_obj] at hu'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hu'
    exact ⟨i, x, u, rfl, hi⟩
  · rintro d l z ⟨i, h⟩
    exact orbitsOver_mono F π (le_iSup R i) z h

variable {π} (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)

include hπ

/-- An orbit lies over `R` when the second entry of any representative does. -/
theorem mem_orbitsOver_mk {R : (extComplex X).Subcomplex} {d : Local.Index n}
    {l : SimplexCategoryᵒᵖ} (x : (F.obj d).obj l) (u : (extComplex P).obj l) :
    (orbitsOver F π R).Mem (d := d) (l := l) (Quot.mk _ (x, u)) ↔
      π.comp (show C(ExtSimplex l.unop.len, P) from u) ∈ R.obj l := by
  refine ⟨?_, fun h ↦ ⟨x, u, rfl, h⟩⟩
  rintro ⟨x', u', e, hu⟩
  obtain ⟨g, hg⟩ := PairOrbit.rel_of_mk_eq e
  have e₂ : π.comp (show C(ExtSimplex l.unop.len, P) from u') =
      π.comp (show C(ExtSimplex l.unop.len, P) from u) := by
    rw [show u' = smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (extComplex P) g u from
      congrArg Prod.snd hg]
    exact ContinuousMap.ext fun s ↦ hπ _ _
  exact e₂ ▸ hu

/-- The orbits over an intersection of two subcomplexes. -/
theorem orbitsOver_inf (R R' : (extComplex X).Subcomplex) :
    orbitsOver F π (R ⊓ R') = Local.Sub.inter (orbitsOver F π R) (orbitsOver F π R') := by
  refine le_antisymm (fun d l z h ↦ ⟨orbitsOver_mono F π inf_le_left z h,
    orbitsOver_mono F π inf_le_right z h⟩) ?_
  rintro d l _ ⟨⟨x, u, rfl, hu⟩, h⟩
  exact ⟨x, u, rfl, hu, (mem_orbitsOver_mk F hπ x u).1 h⟩

variable (R : (extComplex X).Subcomplex)

/-- The orbits of pairs of a simplex of the diagram and a simplex over `R`, inside all orbits. -/
def toOrbitsOverOf :
    letI := (isStable_simplicesOver hπ R).modObj
    PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) F
        (simplicesOver π R).toSSet ⟶ (orbitsOver F π R).toDiagram :=
  letI := (isStable_simplicesOver hπ R).modObj
  haveI := (isStable_simplicesOver hπ R).isModHom_ι
  haveI : ∀ d, IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      ((𝟙 F : _ ⟶ _).app d) := fun _ ↦ isModHom_id
  Local.Sub.lift
    (PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (𝟙 F)
      (simplicesOver π R).ι)
    (orbitsOver F π R)
    fun {d l} z ↦ by
      induction z using Quot.ind with
      | _ w => exact ⟨w.1, w.2.1, rfl, w.2.2⟩

/-- The orbits of pairs over `R` are the orbits of the simplices over `R`. -/
theorem isIso_toOrbitsOverOf :
    letI := (isStable_simplicesOver hπ R).modObj
    IsIso (toOrbitsOverOf F hπ R) := by
  let _ := (isStable_simplicesOver hπ R).modObj
  refine Local.Sub.isIso_lift _ _ (fun {d l} z ↦ ?_) (fun {d l} a b h ↦ ?_) ?_
  · induction z using Quot.ind with
    | _ w => exact ⟨w.1, w.2.1, rfl, w.2.2⟩
  · induction a using Quot.ind with
    | _ w =>
      induction b using Quot.ind with
      | _ w' =>
        obtain ⟨g, hg⟩ := PairOrbit.rel_of_mk_eq (h :
          Quot.mk _ (w.1, w.2.1) = Quot.mk _ (w'.1, w'.2.1))
        exact Quot.sound ⟨g, Prod.ext (congrArg (fun y => y.1) hg :)
          (Subtype.ext (congrArg (fun y => y.2) hg :))⟩
  · rintro d l _ ⟨x, u, rfl, hu⟩
    exact ⟨Quot.mk _ (x, ⟨u, hu⟩), rfl⟩

omit hπ

variable {R} (h : IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) π)
  {R' : (extComplex X).Subcomplex}

include h

/-- Precomposition with the inclusion of the orbits over `R` into those over `R'` is a weak
equivalence into diagrams of Kan complexes. -/
theorem isWeakEquivalence_precomp_orbitsOver [SSet.KanComplex R'.toSSet] (hle : R ≤ R')
    (hw : IsWeakEquivalence (SSet.Subcomplex.homOfLE hle)) (C : Local.Diagram n)
    (hC : ∀ d, SSet.KanComplex (C.obj d)) :
    IsWeakEquivalence
      (coherentNat.precomp (Local.Sub.homOfLE (orbitsOver_mono F π hle)) C) := by
  let _ := (isStable_simplicesOver h.map_smul R).modObj
  let _ := (isStable_simplicesOver h.map_smul R').modObj
  have hle' : simplicesOver π R ≤ simplicesOver π R' := fun c _ hu ↦ hle c hu
  let v := SSet.Subcomplex.homOfLE hle'
  have : IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) v :=
    (isStable_simplicesOver h.map_smul R).isModHom_homOfLE (isStable_simplicesOver h.map_smul R') _
  have : ∀ d, IsModHom (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      ((𝟙 F : _ ⟶ _).app d) := fun _ ↦ isModHom_id
  have := isIso_toOrbitsOverOf F h.map_smul R
  have := isIso_toOrbitsOverOf F h.map_smul R'
  have := isIso_overOrbitMap h R
  have := isIso_overOrbitMap h R'
  have hfree : ∀ (c : SimplexCategoryᵒᵖ) (p : (simplicesOver π R').toSSet.obj c),
      Function.Injective fun g : (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)).obj c ↦
        smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (simplicesOver π R').toSSet g p :=
    fun c p g g' e ↦ smulApp_extSing_injective h c p.1 (congrArg Subtype.val e)
  have : SSet.KanComplex (orbitSSet (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      (simplicesOver π R').toSSet) :=
    HomotopicalAlgebra.isFibrant_of_fibration (overOrbitMap h R')
  have hv : IsWeakEquivalence
      (orbitMap (G := extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) v) := by
    refine (isWeakEquivalence_of_isIso (overOrbitMap h R')).of_comp_right ?_
    have e : orbitMap (G := extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) v ≫ overOrbitMap h R' =
        overOrbitMap h R ≫ SSet.Subcomplex.homOfLE hle := by
      ext c x
      induction x using Quot.ind with
      | _ p => rfl
    rw [e]
    exact (isWeakEquivalence_of_isIso _).comp hw
  have ht : IsWeakEquivalence (coherentNat.precomp (𝟙 F) C) := by
    rw [coherentNat.precomp_id]
    exact isWeakEquivalence_of_isIso _
  have hmap := PairOrbit.isWeakEquivalence_precomp_map (𝟙 F) v C hfree hC ht hv
  have := isIso_precomp (toOrbitsOverOf F h.map_smul R) C
  have := isIso_precomp (toOrbitsOverOf F h.map_smul R') C
  have e : toOrbitsOverOf F h.map_smul R ≫ Local.Sub.homOfLE (orbitsOver_mono F π hle) =
      PairOrbit.map (G := extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (𝟙 F) v ≫
        toOrbitsOverOf F h.map_smul R' := by
    refine NatTrans.ext (funext fun d ↦ NatTrans.ext (funext fun c ↦ ?_))
    ext z
    induction z using Quot.ind
    rfl
  refine (isWeakEquivalence_of_isIso (coherentNat.precomp (toOrbitsOverOf F h.map_smul R) C)
    ).of_comp_right ?_
  rw [← coherentNat.precomp_comp, e, coherentNat.precomp_comp]
  exact (isWeakEquivalence_of_isIso _).comp hmap

/-- **The orbits over `R` include locally into those over `R'`** when the inclusion of `R` is a
weak equivalence and `R'` is a Kan complex. -/
theorem isLocal_orbitsOver [SSet.KanComplex R'.toSSet] (hle : R ≤ R')
    (hw : IsWeakEquivalence (SSet.Subcomplex.homOfLE hle)) :
    Local.IsLocal (Local.Sub.homOfLE (orbitsOver_mono F π hle)) := fun _ hC ↦
  isWeakEquivalence_precomp_orbitsOver F h hle hw _ hC.kan

/-- **Small simplices for orbits over open traces.** For two open sets covering `T` the orbits over
their traces on `T` include locally into the orbits over `T`. -/
theorem isLocal_orbitsOver_cover {U V T : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hT : T ⊆ U ∪ V)
    (hle : Local.Sub.union (orbitsOver F π (extSub (U ∩ T))) (orbitsOver F π (extSub (V ∩ T))) ≤
      orbitsOver F π (extSub T)) :
    Local.IsLocal (Local.Sub.homOfLE hle) := by
  have := kanComplex_extSub T
  revert hle
  rw [← orbitsOver_sup]
  exact fun _ ↦ isLocal_orbitsOver F h (extSub_cover_le U V T)
    (isWeakEquivalence_extSub_cover hU hV hT)

/-- **Exhaustion for orbits.** For a directed family of sets absorbing the compact sets the
orbits over its members include locally into all orbits. -/
theorem isLocal_orbitsOver_exhaust {ι : Type} [Nonempty ι] (W : ι → Set X)
    (hdir : Directed (· ⊆ ·) W) (hcompact : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ W i) :
    Local.IsLocal (Local.Sub.iUnion fun i ↦ orbitsOver F π (extSub (W i))).ι := by
  rw [← orbitsOver_iSup]
  have htop : SSet.KanComplex (⊤ : (extComplex X).Subcomplex).toSSet := by
    have := extSing.kanComplex (X := X)
    exact HomotopicalAlgebra.isFibrant_of_fibration (SSet.Subcomplex.topIso (extComplex X)).hom
  have hw : IsWeakEquivalence
      (SSet.Subcomplex.homOfLE (le_top : (⨆ i, extSub (W i)) ≤ ⊤)) := by
    refine (isWeakEquivalence_of_isIso (SSet.Subcomplex.topIso (extComplex X)).hom).of_comp_right ?_
    exact isWeakEquivalence_iSup_extSub_ι W hdir hcompact
  refine Local.Sub.isLocal_ι_of_le _ (isLocal_orbitsOver F h le_top hw) ?_
  rw [orbitsOver_top]
  have := Local.Sub.isIso_ι_full
    (PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) F (extComplex P))
  exact Local.isLocal_of_isIso _

end CobordismProgram
