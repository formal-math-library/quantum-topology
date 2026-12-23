import Canon.ClassicalLanglands.DModule.IntermediateExtension
import Canon.ClassicalLanglands.DModule.Holonomic.Sanity
import Canon.Lemmas.ClassicalLanglands.DModule.FunctionsCyclic
import Canon.Lemmas.ClassicalLanglands.DModule.Coherent
import Canon.Lemmas.ClassicalLanglands.DModule.Inequality
import Canon.Lemmas.ClassicalLanglands.DModule.PuncturedLineExtension
import Canon.Lemmas.ClassicalLanglands.DModule.PuncturedLineShriek
import Canon.Lemmas.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.ClassicalLanglands.DModule.AffineLineCoordinates
import Canon.Lemmas.ClassicalLanglands.DModule.AffineModule
import Canon.Lemmas.ClassicalLanglands.DModule.HolonomicLocal
import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.SupportTorsion
import Canon.Lemmas.FurtherNotions.DModuleExamples.ImageExtension

/-!
# Tests for intermediate extensions

In coordinates the relations for all of the open give back the functions, and the structure sheaf
of affine space is the intermediate extension of the structure sheaf of all of it. It is not the
one of the empty set, and a module that is zero is not the one of a non-empty reduced scheme.
The delta module at the origin of the affine line is the extension from the origin. From the
punctured line `j_* O`, with a quotient on the origin, and `D/D x∂`, with a submodule there, are
not extensions.

On a smooth variety the intermediate extension of the structure sheaf of an irreducible smooth
subvariety exists, is simple, is unique and is the image of `j_! O → j_* O`.
-/

section

universe w u

noncomputable section

namespace ClassicalLanglands.IntermediateExtensionTests

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace HolonomicTests Opposite
  CharacteristicVarietyTests

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- With no coordinate set to zero the delta module is the module of functions. -/
theorem quotient_deltaRelations_empty {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) :
    Nonempty ((differentialOperatorsOn X V ⧸ deltaRelations hV c ∅)
      ≃ₗ[differentialOperatorsOn X V] dSections (structureModule X) V) := by
  have h : deltaRelations hV c ∅ = Submodule.span (differentialOperatorsOn X V)
      (Set.range (differentialFrameOn X hV c).op) := by
    rw [deltaRelations, Set.image_empty, Set.empty_union, Set.compl_empty, Set.image_univ]
  rw [h]
  exact nonempty_quotient_derivations_equiv_functions hV c

omit [CharZero k] in
/-- On a reduced scheme no coordinate of a non-empty open vanishes everywhere. -/
theorem coordinates_eq_empty [IsReduced X.left] {V : X.left.Opens} {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) (S : Set (Fin n)) (hV : (V : Set X.left).Nonempty)
    (hS : ∀ y ∈ V, ∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) : S = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun i hi => ?_
  have : Nonempty V := hV.to_subtype
  have : Nontrivial Γ(X.left, V) := inferInstance
  have h0 : c.coord i = 0 := (basicOpen_eq_bot_iff _).1 (eq_bot_iff.2 fun y hy =>
    hS y (X.left.basicOpen_le _ hy) i hi hy)
  exact c.basis.ne_zero i (by rw [c.basis_apply, h0, map_zero])

/-- A module that is zero is not the intermediate extension from a non-empty reduced scheme. -/
theorem not_of_isZeroOn [IsReduced X.left] [Nonempty X.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsZeroOn M ⊤) :
    ¬ IsIntermediateExtensionOfStructure X Set.univ M := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨V, hV, n, c, S, hxV, hS, ⟨e⟩⟩ := h (Classical.arbitrary X.left) trivial
  obtain rfl := coordinates_eq_empty c S ⟨_, hxV⟩ fun y hy => (hS y hy).1 trivial
  obtain ⟨f⟩ := quotient_deltaRelations_empty hV c
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  have : Subsingleton (dSections M V) := hM V le_top
  have : Subsingleton Γ(X.left, V) := (e.symm.trans f).symm.toEquiv.subsingleton
  exact not_nontrivial Γ(X.left, V) inferInstance

/-- On a smooth scheme the functions, when holonomic, are the intermediate extension from all of
it. -/
theorem isIntermediateExtension_univ [Smooth X.hom]
    (h : IsHolonomicDModule (structureModule X)) :
    IsIntermediateExtensionOfStructure X Set.univ (structureModule X) := by
  refine ⟨h, fun V hV => ?_, fun N _ hN => ?_, fun x _ => ?_⟩
  · obtain rfl : V = ⊥ := eq_bot_iff.2 fun y hy => (hV hy (subset_closure trivial)).elim
    exact inferInstanceAs (Subsingleton Γ(X.left, ⊥))
  · have hz : ∀ V : (Opens X.left)ᵒᵖ, Subsingleton (N.val.obj V) := fun V =>
      hN V.unop fun y _ => by simp
    exact ⟨fun f => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => by
        ext s
        rw [(hz V).elim s 0, map_zero, map_zero]),
      fun g => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => by
        ext s
        exact (hz V).elim _ _)⟩
  · obtain ⟨U, hxU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X x
    exact ⟨U, hU, n, c, ∅, hxU, fun y _ => by simp, quotient_deltaRelations_empty hU c⟩

variable (k) (n : ℕ)

omit [CharZero k] in
/-- Affine space is smooth of its dimension. -/
theorem smooth_affineSpace : SmoothOfRelativeDimension n (affineSpace k n).hom := by
  change SmoothOfRelativeDimension n (Spec.map _)
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n), CommRingCat.hom_ofHom]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
  simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin n)

omit [CharZero k] in
/-- Functions on affine space are holonomic. -/
theorem isHolonomic_structureModule_affineSpace :
    IsHolonomicDModule (structureModule (affineSpace k n)) := by
  have : SmoothOfRelativeDimension n (affineSpace k n).hom := smooth_affineSpace k n
  have : SmoothOfRelativeDimension n (affineSpace k n).hom := by
    change SmoothOfRelativeDimension n (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n), CommRingCat.hom_ofHom]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
      ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap _).2 ?_)
    simpa using Algebra.isStandardSmoothOfRelativeDimension_mvPolynomial k (Fin n)
  have : Smooth (affineSpace k n).hom := SmoothOfRelativeDimension.smooth n _
  refine (isHolonomicDModule_iff_of_pureDimension (dimensionLocus_affineSpace k n)).2
    ⟨isCoherent_structureModule _, Or.inr ?_⟩
  rw [IsHomeomorph.topologicalKrullDim_eq _ (isHomeomorph_projection_structureModule _)]
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k), zero_add, Nat.card_fin]

/-- The functions on affine space are the intermediate extension from all of it. -/
theorem isIntermediateExtension_affineSpace :
    IsIntermediateExtensionOfStructure (affineSpace k n) Set.univ
      (structureModule (affineSpace k n)) := by
  have : SmoothOfRelativeDimension n (affineSpace k n).hom := smooth_affineSpace k n
  have : Smooth (affineSpace k n).hom := SmoothOfRelativeDimension.smooth n _
  exact isIntermediateExtension_univ (isHolonomic_structureModule_affineSpace k n)

/-- The functions on affine space are not an intermediate extension from the empty set. -/
theorem not_isIntermediateExtension_empty :
    ¬ IsIntermediateExtensionOfStructure (affineSpace k n) ∅
      (structureModule (affineSpace k n)) := by
  rintro ⟨-, h, -⟩
  have : Nontrivial (MvPolynomial (Fin n) k) := inferInstance
  have : Subsingleton Γ((affineSpace k n).left, ⊤) := h ⊤ fun y _ => by simp
  exact not_nontrivial Γ((affineSpace k n).left, ⊤) (functionsIso k n).symm.toEquiv.nontrivial

/-- A global section of a quasi-coherent module on the affine line that is killed by `∂` and
vanishes off the origin is zero. -/
theorem eq_zero_of_killed {N : SheafOfModules.{u} (differentialOperatorSheaf (affineSpace k 1))}
    (hN : isQuasicoherentDModule _ N) (hV : IsAffineOpen (⊤ : (affineSpace k 1).left.Opens))
    (z : dSections N ⊤)
    (hop : (differentialFrameOn (affineSpace k 1) hV (coordinates k 1)).op 0 • z = 0)
    (h0 : IsZeroOn N ((affineSpace k 1).left.basicOpen ((coordinates k 1).coord 0))) : z = 0 := by
  let c := coordinates k 1
  let Φ := differentialFrameOn (affineSpace k 1) hV c
  obtain ⟨j, hj⟩ := exists_pow_smul_eq_zero (M := N) hN hV (c.coord 0) z ((h0 _ le_rfl).elim _ _)
  rw [← coe_differentialFrameOn_coeff _ hV c] at hj
  induction j with
  | zero => simpa using hj
  | succ j ih =>
    refine ih ?_
    have hd : Φ.der 0 (c.coord 0 ^ (j + 1)) =
        algebraMap k Γ((affineSpace k 1).left, ⊤) (j + 1 : ℕ) * c.coord 0 ^ j := by
      change c.deriv 0 (c.coord 0 ^ (j + 1)) = _
      rw [Derivation.leibniz_pow, c.deriv_coord, if_pos rfl, smul_eq_mul, mul_one,
        nsmul_eq_mul, map_natCast, Nat.add_sub_cancel]
    have h1 : Φ.coeff (algebraMap k Γ((affineSpace k 1).left, ⊤) (j + 1 : ℕ)) •
        Φ.coeff (c.coord 0 ^ j) • z = 0 := by
      have hop' : Φ.op 0 • z = 0 := hop
      have hj' : Φ.coeff (c.coord 0 ^ (j + 1)) • z = 0 := hj
      have h := congrArg (· • z) (Φ.op_coeff 0 (c.coord 0 ^ (j + 1)))
      simp only [add_smul, mul_smul, hop', hj', smul_zero, zero_add, hd, map_mul] at h
      exact h.symm
    have hu : IsUnit (Φ.coeff (algebraMap k Γ((affineSpace k 1).left, ⊤) (j + 1 : ℕ))) :=
      ((Ne.isUnit (Nat.cast_ne_zero.2 j.succ_ne_zero)).map _).map _
    exact hu.smul_eq_zero.1 h1

/-- The structure sheaf of the affine line is the intermediate extension from the complement of
the origin, whose boundary is the origin. -/
theorem isIntermediateExtension_puncturedLine :
    IsIntermediateExtensionOfStructure (affineSpace k 1)
      ((affineSpace k 1).left.basicOpen ((coordinates k 1).coord 0))
      (structureModule (affineSpace k 1)) := by
  let c := coordinates k 1
  let W := (affineSpace k 1).left.basicOpen (c.coord 0)
  have : SmoothOfRelativeDimension 1 (affineSpace k 1).hom := smooth_affineSpace k 1
  have : Smooth (affineSpace k 1).hom := SmoothOfRelativeDimension.smooth 1 _
  have : IsAffine (affineSpace k 1).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))))
  have : IsIntegral (affineSpace k 1).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))))
  have hne : (W : Set (affineSpace k 1).left).Nonempty := by
    by_contra h
    have h1 : W = ⊥ := Opens.ext (by simpa using Set.not_nonempty_iff_eq_empty.1 h)
    exact c.basis.ne_zero 0 (by rw [c.basis_apply, (basicOpen_eq_bot_iff _).1 h1, map_zero])
  have hcl : closure (W : Set (affineSpace k 1).left) = Set.univ :=
    (W.2.dense hne).closure_eq
  refine ⟨isHolonomic_structureModule_affineSpace k 1, fun V hV => ?_, fun N hN hNW => ?_,
    fun x hx => ?_⟩
  · obtain rfl : V = ⊥ := eq_bot_iff.2 fun y hy => (hV hy (hcl ▸ trivial)).elim
    exact inferInstanceAs (Subsingleton Γ((affineSpace k 1).left, ⊥))
  · have hW : IsZeroOn N W := fun V hV => hNW V fun y hy hy' =>
      (closure_minimal (fun _ h => h.2) W.2.isClosed_compl hy') (hV hy)
    refine ⟨fun f => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun ⟨V⟩ => ?_),
      fun g => ?_⟩
    · ext s
      rcases eq_or_ne V ⊥ with rfl | hV
      · exact @Subsingleton.elim Γ((affineSpace k 1).left, ⊥) _ _ _
      obtain ⟨y, hy⟩ := nonempty_preirreducible_inter (X := (affineSpace k 1).left) V.2 W.2
        ((Opens.ne_bot_iff_nonempty V).1 hV) hne
      have : Nonempty (V ⊓ W : (affineSpace k 1).left.Opens) := ⟨⟨y, hy⟩⟩
      refine map_injective_of_isIntegral (affineSpace k 1).left
        (homOfLE (inf_le_left : V ⊓ W ≤ V)) ?_
      have : Subsingleton (N.val.obj (op (V ⊓ W))) := hW _ inf_le_right
      have e := PresheafOfModules.naturality_apply f.val (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s
      exact e.symm.trans ((congrArg _ ((hW _ inf_le_right).elim _ 0)).trans
        ((map_zero _).trans (map_zero _).symm))
    · let one : dSections (structureModule (affineSpace k 1)) ⊤ :=
        (1 : Γ((affineSpace k 1).left, ⊤))
      have hop : (differentialFrameOn _ (isAffineOpen_top _) c).op 0 • one = 0 := by
        have h : evalOperators (affineSpace k 1) (isAffineOpen_top _).isCompact
            ((differentialFrameOn _ (isAffineOpen_top _) c).op 0) = c.derivOperator 0 :=
          (AlgEquiv.ofBijective _ (evalOperators_bijective _ (isAffineOpen_top _) c)).apply_symm_apply _
        change (evalOperators (affineSpace k 1) (isAffineOpen_top _).isCompact
          ((differentialFrameOn _ (isAffineOpen_top _) c).op 0)).1
            (1 : Γ((affineSpace k 1).left, ⊤)) = 0
        rw [h]
        exact (c.deriv 0).map_one_eq_zero
      have hz : (g.val.app (op ⊤)).hom one = 0 :=
        eq_zero_of_killed k hN (isAffineOpen_top _) _
          (((g.val.app (op ⊤)).hom.map_smul _ one).symm.trans
            ((congrArg _ hop).trans (map_zero _))) hW
      refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun ⟨V⟩ => ?_)
      ext (s : Γ((affineSpace k 1).left, V))
      have hs : s = mulOn (affineSpace k 1) V s •
          (show dSections (structureModule (affineSpace k 1)) V from
            (1 : Γ((affineSpace k 1).left, V))) := by
        change s = restrictSections (affineSpace k 1) le_rfl s * 1
        rw [restrictSections_self, mul_one]
      have h1 : (g.val.app (op V)).hom (show dSections (structureModule (affineSpace k 1)) V from
          (1 : Γ((affineSpace k 1).left, V))) = 0 := by
        have e := PresheafOfModules.naturality_apply g.val (homOfLE (le_top : V ≤ ⊤)).op one
        refine Eq.trans (congrArg _ (map_one (restrictSections (affineSpace k 1) le_top)).symm) ?_
        exact e.trans ((congrArg _ hz).trans (map_zero _))
      exact (congrArg _ hs).trans (((g.val.app (op V)).hom.map_smul _ _).trans
        ((congrArg _ h1).trans (smul_zero _)))
  · obtain ⟨U, hUW, hxU, m, ⟨d⟩⟩ := exists_affineOpens_coordinateSystem_le (W := W) hx
    exact ⟨U.1, U.2, m, d, ∅, hxU, fun y hy => iff_of_true (hUW hy) (by simp),
      quotient_deltaRelations_empty U.2 d⟩

/-- `j_* O` from the punctured line has a quotient on the origin, so it is not the intermediate
extension. -/
theorem not_isIntermediateExtension_extendFromOpen :
    ¬ IsIntermediateExtensionOfStructure (affineLineOver k) (puncturedLine k)
      (puncturedLineExtension k) := by
  intro h
  obtain ⟨N, g, hN, hW, hg⟩ := exists_ne_zero_map_extendFromOpen k
  refine hg ((h.2.2.1 N hN fun V hV => hW V fun y hy => ?_).2 g)
  by_contra hyW
  refine hV hy (subset_closure ⟨?_, hyW⟩)
  have : IsIntegral (affineLineOver k).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))))
  refine ((puncturedLine k).2.dense ?_).closure_eq ▸ trivial
  by_contra h0
  have h1 : puncturedLine k = ⊥ := Opens.ext (by simpa using Set.not_nonempty_iff_eq_empty.1 h0)
  exact (affineLineCoordinate k).basis.ne_zero 0
    (by rw [(affineLineCoordinate k).basis_apply, (basicOpen_eq_bot_iff _).1 h1, map_zero])

/-- A module generated by one element killed by a function has that function in the annihilator
of the graded module of the filtration generated by the element. -/
theorem C_mem_annihilator_spanFiltration {R D M : Type*} [CommRing R] [Ring D] {m : ℕ}
    [AddCommGroup M] [Module D M] (Φ : DifferentialFrame R D m) {a : R} {g : M}
    (hg : Φ.coeff a • g = 0) (hs : Submodule.span D ({g} : Set M) = ⊤) :
    MvPolynomial.C a ∈ Module.annihilator (MvPolynomial (Fin m) R)
      (Φ.spanFiltration ({g} : Set M) hs).Gr := by
  rw [DifferentialFrame.Filtration.mem_annihilator_iff _ (MvPolynomial.isHomogeneous_C _ a)]
  intro j y hy
  rw [Φ.nf_C, zero_add]
  induction hy using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨P, hP, g', hg', rfl⟩ := hz
    obtain rfl : g' = g := hg'
    refine AddSubgroup.subset_closure
      ⟨-(P * Φ.coeff a - Φ.coeff a * P), neg_mem (Φ.commutator_coeff_mem hP a), g', rfl, ?_⟩
    rw [neg_sub, sub_smul, mul_smul, mul_smul, hg, smul_zero, sub_zero]
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | neg x _ hx => rw [smul_neg]; exact neg_mem hx

/-- A cyclic module on the affine line whose generator is killed by the coordinate has a
characteristic variety of dimension at most one. -/
theorem hasCharDimLE_one {M : Type*} [AddCommGroup M]
    (hV : IsAffineOpen (⊤ : (affineSpace k 1).left.Opens))
    [Module (differentialOperatorsOn (affineSpace k 1) ⊤) M] {g : M}
    (hg : (differentialFrameOn (affineSpace k 1) hV (coordinates k 1)).coeff
      ((coordinates k 1).coord 0) • g = 0)
    (hs : Submodule.span (differentialOperatorsOn (affineSpace k 1) ⊤) ({g} : Set M) = ⊤) :
    (differentialFrameOn (affineSpace k 1) hV (coordinates k 1)).HasCharDimLE M 1 := by
  classical
  let Φ := differentialFrameOn (affineSpace k 1) hV (coordinates k 1)
  let a := (coordinates k 1).coord 0
  have hs' : Submodule.span (differentialOperatorsOn (affineSpace k 1) ⊤)
      (({g} : Finset M) : Set M) = ⊤ := by rwa [Finset.coe_singleton]
  refine DifferentialFrame.hasCharDimLE_of_isGood
    (DifferentialFrame.spanFiltration_isGood (Φ := Φ) {g} hs') fun P _ hP => ?_
  have ha : MvPolynomial.C a ∈ P := by
    refine hP ?_
    convert C_mem_annihilator_spanFiltration Φ hg hs using 4 <;> simp
  let φ : MvPolynomial (Fin 1) k →+*
      MvPolynomial (Fin 1) Γ((affineSpace k 1).left, ⊤) ⧸ P :=
    (Ideal.Quotient.mk P).comp (MvPolynomial.map (algebraMap k _))
  have hC : ∀ q : MvPolynomial (Fin 1) k, Ideal.Quotient.mk P
      (MvPolynomial.C (functionsIso k 1 q)) = φ (MvPolynomial.C (MvPolynomial.constantCoeff q)) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp only [φ, MvPolynomial.constantCoeff_C, RingHom.comp_apply, MvPolynomial.map_C]
      exact congrArg (fun b => Ideal.Quotient.mk P (MvPolynomial.C b))
        (algebraMap_specOver k c).symm
    | add q r hq hr => simp only [map_add, hq, hr]
    | mul_X q i _ =>
      obtain rfl : i = 0 := Subsingleton.elim _ _
      have hX : functionsIso k 1 (MvPolynomial.X 0) = a := rfl
      rw [map_mul, hX, map_mul, map_mul, Ideal.Quotient.eq_zero_iff_mem.2 ha, mul_zero, map_mul,
        MvPolynomial.constantCoeff_X, mul_zero, map_zero, map_zero]
  refine (ringKrullDim_le_of_surjective φ fun q => ?_).trans ?_
  · obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction s using MvPolynomial.induction_on with
    | C b =>
      obtain ⟨r, rfl⟩ := (functionsIso k 1).surjective b
      exact ⟨_, (hC r).symm⟩
    | add q r hq hr =>
      obtain ⟨u, hu⟩ := hq
      obtain ⟨v, hv⟩ := hr
      exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩
    | mul_X q i hq =>
      obtain ⟨u, hu⟩ := hq
      exact ⟨u * MvPolynomial.X i, by
        rw [map_mul, hu, map_mul]; simp [φ, MvPolynomial.map_X]⟩
  · rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_isField (Field.toIsField k)]
    simp

/-- A module on the affine line with sections generated by one killed by the coordinate vanishes
off the origin. -/
theorem isZeroOn_basicOpen_of_generator
    {L : SheafOfModules.{u} (differentialOperatorSheaf (affineSpace k 1))}
    (hL : isQuasicoherentDModule _ L) (hV : IsAffineOpen (⊤ : (affineSpace k 1).left.Opens))
    {z : sectionsModule (affineSpace k 1) L ⊤}
    (hz : (differentialFrameOn (affineSpace k 1) hV (coordinates k 1)).coeff
      ((coordinates k 1).coord 0) • z = 0)
    (hspan : Submodule.span (differentialOperatorsOn (affineSpace k 1) ⊤)
      ({z} : Set (sectionsModule (affineSpace k 1) L ⊤)) = ⊤) :
    IsZeroOn L ((affineSpace k 1).left.basicOpen ((coordinates k 1).coord 0)) := by
  let x := (coordinates k 1).coord 0
  have htor : ∀ t : sectionsModule (affineSpace k 1) L ⊤, ∃ p : ℕ,
      mulOn (affineSpace k 1) ⊤ (x ^ p) • t = 0 := fun t =>
    ((differentialFrameOn (affineSpace k 1) hV (coordinates k 1)).exists_pow_smul_eq_zero_of_span
      hspan x (fun _ h => ⟨1, by rw [pow_one, Set.mem_singleton_iff.1 h]; exact hz⟩) t).imp
      fun p hp =>
        (congrArg (· • t) (coe_differentialFrameOn_coeff (affineSpace k 1) hV _ _)).symm.trans hp
  intro V hVW
  refine ⟨fun s t => ?_⟩
  choose g hgV hxg using fun y : V => hV.exists_basicOpen_le (V := V) ⟨y.1, y.2⟩ trivial
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨_, ((forgetAction (affineSpace k 1)).obj L).isSheaf⟩
    (fun y => (affineSpace k 1).left.basicOpen (g y)) V (fun y => homOfLE (hgV y))
    (fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxg ⟨y, hy⟩⟩) s t fun y => ?_
  have : Subsingleton
      (sectionsModule (affineSpace k 1) L ((affineSpace k 1).left.basicOpen (g y))) := by
    refine subsingleton_of_forall_eq 0 fun a => ?_
    obtain ⟨j, r, hr⟩ := exists_restrictModule_eq_pow_smul hL hV (g y) a
    obtain ⟨v, hv⟩ := exists_mul_pow_restrictSections_eq_one hV (g y) j
    obtain ⟨p, hp⟩ := htor r
    obtain ⟨w, hw⟩ := exists_mul_pow_restrictSections_eq_one hV x p
    have hle : (affineSpace k 1).left.basicOpen (g y) ≤ (affineSpace k 1).left.basicOpen x :=
      (hgV y).trans hVW
    have hw' : restrictSections (affineSpace k 1) hle w * restrictSections (affineSpace k 1)
        ((affineSpace k 1).left.basicOpen_le (g y)) x ^ p = 1 := by
      have h := congrArg (restrictSections (affineSpace k 1) hle) hw
      rwa [map_mul, map_pow, map_one, restrictSections_restrictSections] at h
    have hres : restrictModule (affineSpace k 1) L
        ((affineSpace k 1).left.basicOpen_le (g y)) r = 0 := by
      have h := congrArg (mulOn (affineSpace k 1) _ (restrictSections (affineSpace k 1) hle w) • ·)
        ((restrictModule_pow_smul ((affineSpace k 1).left.basicOpen_le (g y)) x p r).symm.trans
          ((congrArg (restrictModule (affineSpace k 1) L _) hp).trans (map_zero _)))
      simpa only [mulOn_smul_smul, hw', map_one, one_smul, smul_zero] using h
    have h := congrArg (mulOn (affineSpace k 1) _ v • ·) (hr.symm.trans hres)
    simpa only [mulOn_smul_smul, hv, map_one, one_smul, smul_zero] using h
  exact @Subsingleton.elim _ this _ _

/-- The delta module `D/Dx` at the origin of the affine line is the intermediate extension of the
structure sheaf of the origin. -/
theorem exists_isIntermediateExtension_origin :
    ∃ M : SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)),
      IsIntermediateExtensionOfStructure (affineLineOver k)
        {y | y ∉ (affineLineOver k).left.basicOpen ((affineLineCoordinate k).coord 0)} M := by
  have : SmoothOfRelativeDimension 1 (affineSpace k 1).hom := smooth_affineSpace k 1
  have : Smooth (affineSpace k 1).hom := SmoothOfRelativeDimension.smooth 1 _
  have : IsAffine (affineSpace k 1).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))))
  have hV : IsAffineOpen (⊤ : (affineSpace k 1).left.Opens) := isAffineOpen_top _
  have hI : (deltaRelations hV (coordinates k 1) Set.univ).FG :=
    Submodule.fg_span (((Set.finite_univ).image _).union ((Set.toFinite _).image _))
  have : Module.FinitePresentation (differentialOperatorsOn (affineSpace k 1) ⊤)
      (differentialOperatorsOn (affineSpace k 1) ⊤ ⧸
        deltaRelations hV (coordinates k 1) Set.univ) :=
    Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective _)
      (by rw [Submodule.ker_mkQ]; exact hI)
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_isCoherentDModule_linearEquiv hV
    (differentialOperatorsOn (affineSpace k 1) ⊤ ⧸ deltaRelations hV (coordinates k 1) Set.univ)
  have hsmul : ∀ P, P • e (Submodule.mkQ _ 1) = e (Submodule.mkQ _ P) := fun P =>
    (e.map_smul P _).symm.trans
      (congrArg e (((Submodule.mkQ _).map_smul P 1).symm.trans (congrArg _ (mul_one P))))
  have hz : (differentialFrameOn (affineSpace k 1) hV (coordinates k 1)).coeff
      ((coordinates k 1).coord 0) • e (Submodule.mkQ _ 1) = 0 :=
    (hsmul _).trans ((congrArg e ((Submodule.Quotient.mk_eq_zero _).2
      (Submodule.subset_span (Or.inl ⟨0, trivial, rfl⟩)))).trans e.map_zero)
  have hspan : Submodule.span (differentialOperatorsOn (affineSpace k 1) ⊤)
      ({e (Submodule.mkQ _ 1)} : Set (sectionsModule (affineSpace k 1) L ⊤)) = ⊤ :=
    eq_top_iff.2 fun y _ => Submodule.mem_span_singleton.2 <|
      (Submodule.mkQ_surjective _ (e.symm y)).imp fun P hP =>
        (hsmul P).trans ((congrArg e hP).trans (e.apply_symm_apply y))
  have hcl : IsClosed
      {y | y ∉ (affineLineOver k).left.basicOpen ((affineLineCoordinate k).coord 0)} :=
    ((affineSpace k 1).left.basicOpen ((coordinates k 1).coord 0)).2.isClosed_compl
  refine ⟨L, isHolonomicDModule_of_forall_exists hL fun _ =>
      ⟨⟨⊤, hV⟩, 1, coordinates k 1, trivial, hasCharDimLE_one k hV hz hspan⟩,
    fun V hVY => isZeroOn_basicOpen_of_generator k hL.1 hV hz hspan V fun y hy => ?_,
    fun N _ hN => ?_,
    fun x _ => ⟨⊤, hV, 1, coordinates k 1, Set.univ, trivial,
      fun y _ => ⟨fun h i _ => Subsingleton.elim 0 i ▸ h, fun h => h 0 trivial⟩, ⟨e⟩⟩⟩
  · by_contra h
    exact hVY hy (subset_closure h)
  · have hN0 : ∀ V : ((affineSpace k 1).left.Opens)ᵒᵖ, Subsingleton (N.val.obj V) := fun V =>
      hN V.unop fun y _ => by
        show y ∈ (closure (_ \ _))ᶜ
        rw [hcl.closure_eq, sdiff_self, Set.bot_eq_empty, closure_empty, Set.compl_empty]
        trivial
    exact ⟨fun f => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => by
        ext s
        rw [(hN0 V).elim s 0, map_zero, map_zero]),
      fun g => SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun V => by
        ext s
        exact (hN0 V).elim _ _)⟩

/-- A holonomic module that is `O` on the punctured line and has no quotient on the origin need
not be the intermediate extension: `D/D x∂` has a submodule there. -/
theorem exists_not_isIntermediateExtension_shriek :
    ∃ M : SheafOfModules.{u} (differentialOperatorSheaf (affineLineOver k)),
      IsHolonomicDModule M ∧
        (∀ N, isQuasicoherentDModule _ N → IsZeroOn N (puncturedLine k) →
          ∀ g : M ⟶ N, g = 0) ∧
        (∃ (hW : IsAffineOpen (puncturedLine k))
          (c : CoordinateSystem k Γ((affineLineOver k).left, puncturedLine k) (Fin 1)),
          Nonempty ((differentialOperatorsOn (affineLineOver k) (puncturedLine k) ⧸
              Submodule.span (differentialOperatorsOn (affineLineOver k) (puncturedLine k))
                (Set.range (differentialFrameOn (affineLineOver k) hW c).op))
            ≃ₗ[differentialOperatorsOn (affineLineOver k) (puncturedLine k)]
              dSections M (puncturedLine k))) ∧
        ¬ IsIntermediateExtensionOfStructure (affineLineOver k) (puncturedLine k) M := by
  obtain ⟨M, hM, hg, he, N, hN, hNW, f, hf⟩ := exists_puncturedLineShriek k
  refine ⟨M, hM, hg, he, fun h => hf ((h.2.2.1 N hN fun V hV => hNW V fun y hy => ?_).1 f)⟩
  by_contra hyW
  refine hV hy (subset_closure ⟨?_, hyW⟩)
  have : IsIntegral (affineLineOver k).left :=
    inferInstanceAs (IsIntegral (Spec (CommRingCat.of (MvPolynomial (Fin 1) k))))
  refine ((puncturedLine k).2.dense ?_).closure_eq ▸ trivial
  by_contra h0
  have h1 : puncturedLine k = ⊥ := Opens.ext (by simpa using Set.not_nonempty_iff_eq_empty.1 h0)
  exact (affineLineCoordinate k).basis.ne_zero 0
    (by rw [(affineLineCoordinate k).basis_apply, (basicOpen_eq_bot_iff _).1 h1, map_zero])

section Varieties

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [Smooth Z.hom]

/-- **On a smooth variety it exists, is simple and is unique**, for an immersion `f : Z → X` of an
irreducible smooth variety. -/
theorem exists_isSimple_unique [CompactSpace X.left] [IrreducibleSpace Z.left] (f : Z ⟶ X)
    [IsImmersion f.left] :
    ∃ M, IsIntermediateExtensionOfStructure X (Set.range f.left) M ∧ IsSimpleDModule M ∧
      ∀ N, IsIntermediateExtensionOfStructure X (Set.range f.left) N → Nonempty (N ≅ M) := by
  have hY := f.left.isLocallyClosed_range
  have hirr : IsIrreducible (Set.range f.left) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ Z.left).image _ f.left.continuous.continuousOn
  obtain ⟨M, hM⟩ := exists_isIntermediateExtensionOfStructure_of_isImmersion f
  exact ⟨M, hM, hM.isSimpleDModule hY hirr, fun N hN => hN.nonempty_iso hY hirr hM⟩

/-- **It is the image of `j_! O → j_* O`**, for an affine immersion `j` of a smooth connected
variety: there is a map from `j_! O` to `j_* O` that is an isomorphism off the boundary of `Z`, and
the intermediate extension is the image of each. -/
theorem iso_image_extensionMap
    [∀ X : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (n : ℕ) [SmoothOfRelativeDimension n X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
    [ConnectedSpace Z.left] (j : Z ⟶ X) [IsImmersion j.left] [IsAffineHom j.left]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hM : IsIntermediateExtensionOfStructure X (Set.range j.left) M) :
    let O := (DerivedCategory.singleFunctor _ 0).obj (structureModule Z)
    let P := (DerivedCategory.homologyFunctor _ 0).obj ((exceptionalDirectImage j).obj O)
    let Q := (DerivedCategory.homologyFunctor _ 0).obj ((directImage j).obj O)
    (∃ φ : P ⟶ Q, IsExtensionMap j φ) ∧
      ∀ φ : P ⟶ Q, IsExtensionMap j φ → Nonempty (M ≅ Limits.image φ) :=
  exists_isExtensionMap_iso_image_of_isIntermediateExtension n j hM

end Varieties

end ClassicalLanglands.IntermediateExtensionTests

end

end
