/-
Tests for cobordisms, their equivalence, composites and the Lagrangian conditions.
-/
import Canon.FiniteTypeFoundations.Cobordism.Basic
import Canon.FiniteTypeFoundations.Cobordism.Identity
import Canon.Lemmas.FiniteTypeFoundations.Examples.CapCobordism
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism
import Canon.Lemmas.FiniteTypeFoundations.Examples.LagrangianCups
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Examples.NotLagrangian
import Canon.Lemmas.FiniteTypeFoundations.Examples.ProductOrientation
import Canon.Lemmas.FiniteTypeFoundations.Examples.TwistedIdentity
import Canon.Lemmas.FiniteTypeFoundations.IdentityCobordism
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeAssoc
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnits

/-!
# Tests for cobordisms

Cobordisms exist between surfaces of equal and of different genus; equivalence is an equivalence
relation which is neither trivial nor discrete; the product stacked on itself is itself.
-/

noncomputable section

namespace FiniteTypeFoundations.CobordismSanity

open AlgebraicTopology Set Topology TopManifold LocalDegree

variable {g h f : ℕ}

/-- The cube, the products and the handlebodies are cobordisms. -/
theorem exists_cobordism (g : ℕ) :
    Nonempty (Cobordism 0 0) ∧ Nonempty (Cobordism g g) ∧ Nonempty (Cobordism g 0) :=
  ⟨⟨cubeCobordism⟩, ⟨Cobordism.identity g⟩,
    let ⟨M, _⟩ := exists_capCobordism g
    ⟨M⟩⟩

/-- **The cube with the inclusion of its boundary is a cobordism, and without its centre it carries
none**: cobordisms are compact. -/
theorem exists_cube_and_isEmpty_punctured :
    (∃ (M : Cobordism 0 0) (e : M.carrier ≃ₜ standardCube), ∀ p, (e (M.param p) : Space) = p) ∧
      ∀ M : Cobordism 0 0, IsEmpty (M.carrier ≃ₜ {q : Space // q ∈ standardCube ∧ q ≠ 0}) := by
  refine ⟨⟨cubeCobordism, Homeomorph.refl _, fun _ => rfl⟩, fun M => ⟨fun e => ?_⟩⟩
  have := M.compactSpace
  have hc : IsClosed {q : Space | q ∈ standardCube ∧ q ≠ 0} :=
    (isCompact_iff_compactSpace.2 e.compactSpace).isClosed
  obtain ⟨q, ⟨hq, hq'⟩, h0⟩ := (dense_compl_singleton (0 : Space)).inter_open_nonempty _
    (hc.isOpen_compl.inter isOpen_interior)
    ⟨0, fun h => h.2 rfl, (by simp [interior_standardCube] : (0 : Space) ∈ interior standardCube)⟩
  exact hq ⟨interior_subset hq', h0⟩

/-- The top and the bottom surface are embedded disjointly in the boundary. -/
theorem ends_disjoint (M : Cobordism g f) :
    IsEmbedding M.top ∧ IsEmbedding M.bottom ∧ Disjoint (range M.top) (range M.bottom) ∧
      range M.top ∪ range M.bottom ⊆ manifoldBoundary 3 M.carrier := by
  refine ⟨M.isEmbedding_param.comp (isEmbedding_modelTop g f),
    M.isEmbedding_param.comp (isEmbedding_modelBottom g f), ?_, ?_⟩
  · rw [Set.disjoint_iff]
    rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    have e : (y : Space) - vertical = (x : Space) + vertical :=
      congrArg Subtype.val (M.isEmbedding_param.injective hy)
    have e2 := congrArg (fun q : Space => q 2) e
    simp [vertical] at e2
    linarith [x.2.2.2.1, apply_two_le y.2]
  · exact union_subset (range_subset_iff.2 fun x => M.param_mem_boundary _)
      (range_subset_iff.2 fun x => M.param_mem_boundary _)

/-- There are cobordisms, and in each the side meets the bottom surface only along the rim, at
the lowest height. -/
theorem nonempty_and_side_meets_bottom_on_rim :
    Nonempty (Cobordism 0 0) ∧
      ∀ (M : Cobordism 0 0) (p : sideFaces), M.side p ∈ range M.bottom → (p : Space) 2 = -1 := by
  refine ⟨⟨cubeCobordism⟩, fun M p ⟨x, hx⟩ => ?_⟩
  have e : (x : Space) - vertical = (p : Space) :=
    congrArg Subtype.val (M.isEmbedding_param.injective hx)
  rcases x.2.2.2.2 with ⟨hz, -⟩ | ⟨k, -⟩
  · simp [← e, vertical, hz]
  · exact k.elim0

/-- Some cobordism is a manifold, and all cobordisms are metrizable. -/
theorem exists_manifold_and_forall_metrizable :
    (∃ M : Cobordism 0 0, IsTopologicalManifold 3 M.carrier) ∧
      ∀ M : Cobordism 0 0, TopologicalSpace.MetrizableSpace M.carrier := by
  refine ⟨⟨cubeCobordism, cubeCobordism.isTopologicalManifold⟩, fun M => ?_⟩
  have := M.compactSpace
  have := M.isTopologicalManifold.t2Space
  have := M.isTopologicalManifold.secondCountableTopology
  infer_instance

/-- The boundary is the top, the side and the bottom. -/
theorem boundary_eq (M : Cobordism g f) :
    manifoldBoundary 3 M.carrier = range M.top ∪ range M.side ∪ range M.bottom := by
  rw [← M.range_param]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨⟨p, hp⟩, rfl⟩
    rcases hp with (⟨x, hx, e⟩ | hs) | ⟨x, hx, e⟩
    · exact Or.inl (Or.inl ⟨⟨x, hx⟩, congrArg M.param (Subtype.ext e)⟩)
    · exact Or.inl (Or.inr ⟨⟨p, hs⟩, congrArg M.param (Subtype.ext rfl)⟩)
    · exact Or.inr ⟨⟨x, hx⟩, congrArg M.param (Subtype.ext e)⟩
  · rintro _ ((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) <;> exact ⟨_, rfl⟩

/-- **The parametrisation determines the orientation**: for the cube it preserves one, and no
cobordism has two orientations which its parametrisation preserves. -/
theorem orientation_unique :
    (∃ M : Cobordism 0 0, PreservesBoundaryOrientation M.orientation M.param) ∧
      ∀ {g f : ℕ} (M : Cobordism g f) (o : TopManifold.Orientation 3 M.carrier),
        PreservesBoundaryOrientation o M.param →
          M.orientation.PreservesOn o (id : M.carrier → M.carrier) univ :=
  ⟨⟨cubeCobordism, cubeCobordism.preservesBoundaryOrientation⟩, fun M _ ho =>
    have := M.compactSpace
    have := M.connectedSpace
    preservesOn_of_param M.isTopologicalManifold M.isTopologicalManifold
      M.preservesBoundaryOrientation ho (Homeomorph.refl _) fun _ => rfl⟩

/-- The opposite orientation is not preserved by the parametrisation. -/
theorem exists_not_preserves :
    ∃ (M : Cobordism 0 0) (o : TopManifold.Orientation 3 M.carrier),
      ¬ PreservesBoundaryOrientation o M.param := by
  let M := cubeCobordism
  have := M.compactSpace
  have := M.connectedSpace
  have hM := M.isTopologicalManifold
  have := hM.t2Space
  have hf := isFamilyOn_localClass M.orientation hM
  obtain ⟨o, ho⟩ := exists_orientation hM hf.neg
  refine ⟨M, o, fun h => ?_⟩
  have hid : IsOpenEmbedding ((univ : Set M.carrier).domRestrict (id : M.carrier → M.carrier)) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  have hp := (preservesOn_iff hM hM isOpen_univ hid).1
    (preservesOn_of_param hM hM M.preservesBoundaryOrientation h (Homeomorph.refl _) fun _ => rfl)
  obtain ⟨ψ, hψ, -⟩ := preservesBoundaryOrientation_iff.1 M.preservesBoundaryOrientation
  have hx := hψ.mapsTo_interior patchInterior_nonempty
  have e := (hp _ (mem_univ _) hx).unique (Carries.self _ _)
  exact hf.ne_neg hx (e.symm.trans (ho _ hx))

/-- **The outward normal comes first**: the orientation of `F_g × [-1, 1]` which its parametrisation
preserves is, over the patch, the standard one of three-space all along the interval, the surface
followed by the upward direction.  So the bottom end gets the opposite of the surface's own. -/
theorem exists_standard_orientation (g : ℕ) :
    ∃ (φ : Space → (Cobordism.identity g).carrier)
      (hφ : ContinuousOn φ {q | q 0 ∈ Ioo (-1) 1 ∧ q 1 ∈ Ioo (1 / 2) 1 ∧ q 2 ∈ Ioc (-1) 1}),
      ∀ q : Space, q 0 ∈ Ioo (-1) 1 → q 1 ∈ Ioo (1 / 2) 1 → q 2 ∈ Ioo (-1) 1 →
        (((φ q).1 : Space) = !₂[q 0, q 1, 0] ∧ ((φ q).2 : ℝ) = q 2) ∧
        ∃ h : φ q ∈ manifoldInterior 3 (Cobordism.identity g).carrier,
          HasSimplexClass hφ (φ q) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
            ((homologyAlong.map ℤ
              (Subtype.val : manifoldInterior 3 (Cobordism.identity g).carrier → _)
              continuous_subtype_val Subtype.val_injective ⟨φ q, h⟩ 3).hom
              ((Cobordism.identity g).orientation.toFun ⟨φ q, h⟩).val) :=
  Cobordism.identity_orientation_standard g

/-- **The first, second and third coordinate are positive in this order under the patch**, in
whatever box: every box which extends the parametrisation of a cobordism carries the standard basis
of three-space to its orientation. -/
theorem nonempty_and_patch_positive :
    Nonempty (Cobordism 0 0) ∧ ∀ {g f : ℕ} (M : Cobordism g f) {ψ : Space → M.carrier}
      (hψ : ContinuousOn ψ patchBox), IsOpenEmbedding (patchBox.domRestrict ψ) →
      (∀ (p : modelSurface g f) (q : patchBox),
        (q : Space) 2 = 1 → (p : Space) = q → M.param p = ψ q) →
      ∀ q ∈ patchBox, q 2 < 1 → ∃ h : ψ q ∈ manifoldInterior 3 M.carrier,
        HasSimplexClass hψ (ψ q) (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
          ((homologyAlong.map ℤ (Subtype.val : manifoldInterior 3 M.carrier → M.carrier)
            continuous_subtype_val Subtype.val_injective ⟨ψ q, h⟩ 3).hom
            (M.orientation.toFun ⟨ψ q, h⟩).val) := by
  refine ⟨⟨cubeCobordism⟩, fun M ψ hψ he hp q hq h2 => ?_⟩
  obtain ⟨φ, hφ, hc⟩ := preservesBoundaryOrientation_iff.1 M.preservesBoundaryOrientation
  have h : IsPatch M.param ψ := ⟨hψ, he, hp⟩
  have hM := M.isTopologicalManifold
  have hqD : q ∈ patchInterior := ⟨hq.1, hq.2.1, hq.2.2.1, h2⟩
  refine ⟨h.mapsTo_interior hqD, ?_⟩
  rw [localClass_eq M.orientation ⟨ψ q, h.mapsTo_interior hqD⟩]
  exact (hasSimplexClass_iff_carries hψ h.injOn isOpen_patchInterior patchInterior_subset hqD _).2
    (h.carries_of_carries hφ hM (isFamilyOn_localClass _ hM) hc hqD)

/-- A constant map preserves no orientation. -/
theorem exists_not_preserves_const :
    ∃ (M : Cobordism 0 0) (x : M.carrier),
      ¬ PreservesBoundaryOrientation M.orientation (ContinuousMap.const (modelSurface 0 0) x) := by
  have := cubeCobordism.connectedSpace
  obtain ⟨x⟩ := this.toNonempty
  refine ⟨cubeCobordism, x, ?_⟩
  rintro ⟨ψ, hψ, he, hp, -⟩
  have key : ∀ a : ℝ, ∀ ha : a ∈ Ioo (-1 : ℝ) 1,
      ψ !₂[a, 3 / 4, 1] = x := fun a ha => by
    have hq : (!₂[a, 3 / 4, 1] : Space) ∈ patchBox := by
      refine ⟨by simpa using ha, ?_, ?_⟩ <;> (simp; try norm_num)
    obtain ⟨ha₁, ha₂⟩ := ha
    have hm : (!₂[a, 3 / 4, 1] : Space) ∈ modelSurface 0 0 := mem_modelSurface_of_patch hq (by simp)
    exact (hp ⟨_, hm⟩ ⟨_, hq⟩ (by simp) rfl).symm
  have h0 : (!₂[0, 3 / 4, 1] : Space) ∈ patchBox := by
    refine ⟨?_, ?_, ?_⟩ <;> (simp; try norm_num)
  have h1 : (!₂[1 / 2, 3 / 4, 1] : Space) ∈ patchBox := by
    refine ⟨?_, ?_, ?_⟩ <;> (simp; try norm_num)
  have e := he.injective (a₁ := (⟨_, h0⟩ : patchBox)) (a₂ := ⟨_, h1⟩)
    ((key 0 (by norm_num)).trans (key (1 / 2) (by norm_num)).symm)
  have e0 := congrArg (fun q : patchBox => (q : Space) 0) e
  norm_num at e0

/-- Equivalence is an equivalence relation. -/
theorem equivalence : Equivalence (Cobordism.Equivalent (g := g) (f := f)) :=
  Cobordism.equivalence_equivalent

/-- The product with a twisted top has the same manifold and is not equivalent to the product. -/
theorem exists_homeomorph_not_equivalent (i : Fin g) :
    ∃ M N : Cobordism g g, Nonempty (M.carrier ≃ₜ N.carrier) ∧ ¬ M.Equivalent N :=
  let ⟨N, e, hN⟩ := exists_twisted_not_equivalent i
  ⟨Cobordism.identity g, N, ⟨e⟩, fun h => hN h.symm⟩

/-- A homeomorphism which carries one parametrisation to the other is an equivalence: the clause on
the orientations is then automatic. -/
theorem equivalent_iff_homeomorph (M N : Cobordism g f) :
    M.Equivalent N ↔ ∃ F : M.carrier ≃ₜ N.carrier, ∀ p, F (M.param p) = N.param p :=
  ⟨fun ⟨F, hF, _⟩ => ⟨F, hF⟩, fun ⟨F, hF⟩ => Cobordism.equivalent_of_homeomorph F hF⟩

/-- Classes are equal exactly when the cobordisms are equivalent. -/
theorem class_eq_iff (M N : Cobordism g f) :
    (Quot.mk _ M : CobordismClass g f) = Quot.mk _ N ↔ M.Equivalent N :=
  ⟨Cobordism.equivalent_of_mk_eq, fun h => Quot.sound h⟩

/-- Two classes of cobordisms from `F₁` to itself differ. -/
theorem exists_classes_ne : ∃ c d : CobordismClass 1 1, c ≠ d :=
  let ⟨M, N, _, h⟩ := exists_homeomorph_not_equivalent (0 : Fin 1)
  ⟨Quot.mk _ M, Quot.mk _ N, fun e => h (Cobordism.equivalent_of_mk_eq e)⟩

/-- The class remembers the parametrisation: one manifold carries two classes. -/
theorem exists_homeomorph_classes_ne :
    ∃ M N : Cobordism 1 1, Nonempty (M.carrier ≃ₜ N.carrier) ∧
      CobordismClass.mk M ≠ CobordismClass.mk N :=
  let ⟨M, N, e, h⟩ := exists_homeomorph_not_equivalent (0 : Fin 1)
  ⟨M, N, e, fun c => h (Cobordism.equivalent_of_mk_eq c)⟩

/-- **The product stacked on itself is itself.** -/
theorem exists_isComposite_self (g : ℕ) :
    ∃ M : Cobordism g g, Cobordism.IsComposite M M M :=
  ⟨Cobordism.mappingCylinder _ FixesRim.refl,
    Cobordism.isComposite_mappingCylinder FixesRim.refl FixesRim.refl⟩

/-- **Stacked mapping cylinders**: the cylinder of `φ` on that of `ψ` is that of `ψ ∘ φ`. -/
theorem isComposite_cylinders {φ ψ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ)
    (hψ : FixesRim ψ) :
    Cobordism.IsComposite (Cobordism.mappingCylinder φ hφ) (Cobordism.mappingCylinder ψ hψ)
      (Cobordism.mappingCylinder (φ.trans ψ) (hφ.trans hψ)) :=
  Cobordism.isComposite_mappingCylinder hφ hψ

/-- The cylinder of a twist stacked on itself is not that cylinder. -/
theorem twist_not_isComposite_self (i : Fin g) :
    let M := Cobordism.mappingCylinder (handleTwist i) (fixesRim_handleTwist i)
    ¬ Cobordism.IsComposite M M M := by
  intro M h
  have e := ((isComposite_cylinders (fixesRim_handleTwist i) (fixesRim_handleTwist i)).equivalent h
    (Cobordism.Equivalent.refl M) (Cobordism.Equivalent.refl M)).firstHomologyMap_eq
  have hb : Function.Bijective
      (firstHomologyMap (handleTwist i : C(standardSurface g, standardSurface g))) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso
      (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 (handleTwist i)).hom
  refine firstHomologyMap_handleTwist_ne i (LinearMap.ext fun a => hb.1 ?_)
  have ea := SingularHomology.integralH1.map_comp_apply
    (handleTwist i : C(standardSurface g, standardSurface g))
    (handleTwist i : C(standardSurface g, standardSurface g)) a
  exact (ea.symm.trans (LinearMap.congr_fun e a)).trans
    (congrArg _ (LinearMap.congr_fun SingularHomology.integralH1.map_id a)).symm

/-- **Being a composite is a property of the classes**: cobordisms equivalent to two cobordisms and
to a composite of theirs, on the top, the bottom and the side, are in the same relation. -/
theorem isComposite_of_equivalent {M M' : Cobordism g h} {N N' : Cobordism h f}
    {P P' : Cobordism g f} (hM : M.Equivalent M') (hN : N.Equivalent N') (hP : P.Equivalent P')
    (hc : Cobordism.IsComposite M N P) : Cobordism.IsComposite M' N' P' := by
  obtain ⟨F, hF, -⟩ := hM
  obtain ⟨G, hG, -⟩ := hN
  obtain ⟨H, hH, -⟩ := hP
  obtain ⟨i, j, hi, hj, hu, hij, ht, hb, hs, hs'⟩ := hc
  have key : ∀ p p', (P.param p = i (M.param p') → P'.param p = H (i (F.symm (M'.param p')))) :=
    fun p p' e => by rw [← hH, e, ← hF, F.symm_apply_apply]
  have key' : ∀ p p', (P.param p = j (N.param p') → P'.param p = H (j (G.symm (N'.param p')))) :=
    fun p p' e => by rw [← hH, e, ← hG, G.symm_apply_apply]
  refine ⟨⟨fun a => H (i (F.symm a)), by fun_prop⟩, ⟨fun b => H (j (G.symm b)), by fun_prop⟩,
    H.isEmbedding.comp (hi.comp F.symm.isEmbedding), H.isEmbedding.comp (hj.comp G.symm.isEmbedding),
    ?_, fun a b => ?_, fun x => key _ _ (ht x), fun x => key' _ _ (hb x),
    fun p q h0 h1 h2 => key _ _ (hs p q h0 h1 h2), fun p q h0 h1 h2 => key' _ _ (hs' p q h0 h1 h2)⟩
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨a, ha⟩ | ⟨b, hb⟩ := hu.symm ▸ mem_univ (H.symm z)
    · exact .inl ⟨F a, by simp [ha]⟩
    · exact .inr ⟨G b, by simp [hb]⟩
  · refine H.injective.eq_iff.trans ((hij _ _).trans (exists_congr fun x => ?_))
    rw [F.symm_apply_eq, G.symm_apply_eq, show F (M.bottom x) = M'.bottom x from hF _,
      show G (N.top x) = N'.top x from hG _]

/-- Composites are associative. -/
theorem composite_assoc {l : ℕ} {M : Cobordism g h} {N : Cobordism h l} {K : Cobordism l f}
    {P₁ : Cobordism g l} {P Q : Cobordism g f} {Q₁ : Cobordism h f}
    (h₁ : Cobordism.IsComposite M N P₁) (hP : Cobordism.IsComposite P₁ K P)
    (h₂ : Cobordism.IsComposite N K Q₁) (hQ : Cobordism.IsComposite M Q₁ Q) : P.Equivalent Q :=
  h₁.assoc hP h₂ hQ

/-- Composites exist and are unique up to equivalence, and the product is a two-sided unit. -/
theorem composite_laws (M : Cobordism g h) (N : Cobordism h f) :
    (∃ P : Cobordism g f, Cobordism.IsComposite M N P) ∧
      (∀ P P' : Cobordism g f, Cobordism.IsComposite M N P → Cobordism.IsComposite M N P' →
        P.Equivalent P') ∧
      (∀ P : Cobordism g h, Cobordism.IsComposite (Cobordism.identity g) M P → P.Equivalent M) ∧
      ∀ P : Cobordism g h, Cobordism.IsComposite M (Cobordism.identity h) P → P.Equivalent M :=
  ⟨Cobordism.exists_isComposite M N,
    fun _ _ hP hP' => hP.equivalent hP' (Cobordism.Equivalent.refl M) (Cobordism.Equivalent.refl N),
    fun _ hP => hP.equivalent_of_identity_left, fun _ hP => hP.equivalent_of_identity_right⟩

/-- In a composite the upper factor keeps its orientation. -/
theorem exists_preservesOn_upper {M : Cobordism g h} {N : Cobordism h f} {P : Cobordism g f}
    (hP : Cobordism.IsComposite M N P) :
    ∃ i : C(M.carrier, P.carrier), IsEmbedding i ∧ (∀ x, P.top x = i (M.top x)) ∧
      M.orientation.PreservesOn P.orientation i (range M.bottom)ᶜ := by
  obtain ⟨i, j, hi, hj, hcov, hmeet, htop, -, -, -⟩ := hP
  have hG := Cobordism.isSeamGluing_of_isComposite hi hj hcov hmeet
  have := M.compactSpace
  have := M.connectedSpace
  have hM := M.isTopologicalManifold
  have hP' := P.isTopologicalManifold
  have := hM.t2Space
  have := hP'.t2Space
  have := regularSpace_of_manifold hM
  have := regularSpace_of_manifold hP'
  have := hG.left.compactSpace_surface
  let C : Set M.carrier := (range M.bottom)ᶜ
  have hC : IsOpen C := (isCompact_range M.bottom.continuous).isClosed.isOpen_compl
  have hφ : IsOpenEmbedding (C.domRestrict i) := by
    refine ⟨hi.comp IsEmbedding.subtypeVal, ?_⟩
    have := hG.isOpen_union_image hC (isOpen_empty (X := N.carrier)) fun x =>
      iff_of_false (fun a => a ⟨x, rfl⟩) (notMem_empty _)
    rw [image_empty, union_empty] at this
    rwa [Set.range_domRestrict]
  obtain ⟨ψ, hψ, hc⟩ := preservesBoundaryOrientation_iff.1 M.preservesBoundaryOrientation
  obtain ⟨ψ', hψ', hc'⟩ := preservesBoundaryOrientation_iff.1 P.preservesBoundaryOrientation
  have hI : manifoldInterior 3 M.carrier ⊆ C := fun x hx ⟨y, hy⟩ =>
    hx (hy ▸ M.param_mem_boundary _)
  have hψC : MapsTo ψ patchBox C := fun q hq => by
    by_cases h2 : q 2 = 1
    · rintro ⟨y, hy⟩
      have e := M.isEmbedding_param.injective
        (hy.trans (hψ.eq_param ⟨q, mem_modelSurface_of_patch hq h2⟩ ⟨q, hq⟩ h2 rfl).symm)
      have e2 := congrArg (fun p : modelSurface g h => (p : Space) 1) e
      have e3 := congrArg (fun p : modelSurface g h => (p : Space) 2) e
      simp [modelBottom, vertical] at e2 e3
      linarith [apply_two_le y.2]
    · exact hI (hψ.mapsTo_interior ⟨hq.1, hq.2.1, hq.2.2.1, lt_of_le_of_ne hq.2.2.2 h2⟩)
  have hφψ : IsPatch P.param (i ∘ ψ) := by
    let ψC : patchBox → C := fun q => ⟨ψ q, hψC q.2⟩
    have hψCe : IsOpenEmbedding ψC :=
      IsOpenEmbedding.of_comp _ hC.isOpenEmbedding_subtypeVal hψ.isOpenEmbedding
    refine ⟨i.continuous.comp_continuousOn hψ.continuousOn, hφ.comp hψCe, fun p q h2 hpq => ?_⟩
    obtain ⟨x, hx, e⟩ : (q : Space) ∈ (· + vertical) '' standardSurface g := by
      rcases (hpq ▸ p.2 : (q : Space) ∈ modelSurface g f) with (h | h) | ⟨x, hx, e⟩
      · exact h
      · exact absurd h.1 (max_lt (abs_lt.2 ⟨q.2.1.1, q.2.1.2⟩)
          (abs_lt.2 ⟨by linarith [q.2.2.1.1], q.2.2.1.2⟩)).ne
      · have := congrArg (fun z : Space => z 2) e
        simp [vertical] at this
        linarith [apply_two_le hx]
    have ep : P.param p = P.top ⟨x, hx⟩ := congrArg P.param (Subtype.ext (hpq.trans e.symm))
    exact ep.trans ((htop _).trans (congrArg i (hψ.eq_param _ q h2 e)))
  let q₀ : Space := !₂[0, 3 / 4, 1 / 2]
  have hq₀ := patchInterior_nonempty
  have hat : Carries (localClass M.orientation) (localClass P.orientation) i (ψ q₀) :=
    Carries.of_comp isOpen_patchInterior hq₀ hψ.isOpenEmbedding_interior (hc q₀ hq₀)
      (hφψ.carries_of_carries hψ' hP' (isFamilyOn_localClass _ hP') hc' hq₀)
  refine ⟨i, hi, htop, (preservesOn_iff hM hP' hC hφ).2 fun x hxC hxI => ?_⟩
  have hO := LocalDegree.isOpen_manifoldInterior hM
  exact LocalDegree.carries_of_carries (isFamilyOn_localClass _ hM) (isFamilyOn_localClass _ hP')
    (isPreconnected_iff_preconnectedSpace.2
      hM.pathConnectedSpace_manifoldInterior.connectedSpace.toPreconnectedSpace)
    (hφ.comp (IsOpenEmbedding.of_comp (inclusion hI) hC.isOpenEmbedding_subtypeVal
      hO.isOpenEmbedding_subtypeVal))
    (fun y hy => (mem_manifoldInterior_iff_of_embedding hC hφ (hI hy)).2 hy)
    (hψ.mapsTo_interior hq₀) hat hxI

/-- The twisted product is no composite of the product with itself. -/
theorem exists_not_isComposite (i : Fin g) :
    ∃ M N : Cobordism g g, ¬ Cobordism.IsComposite M M N :=
  let ⟨N, hN⟩ := exists_not_equivalent_identity i
  ⟨Cobordism.identity g, N, fun h => hN h.equivalent_of_identity_left⟩

/-- The products and the cube are Lagrangian, and a composite of Lagrangian cobordisms is. -/
theorem isLagrangian_examples (g : ℕ) :
    (Cobordism.identity g).IsLagrangian ∧ cubeCobordism.IsLagrangian :=
  ⟨Cobordism.isLagrangian_identity g, isLagrangian_cubeCobordism⟩

/-- The first condition does not suffice: a product with its top turned along the bands is not
Lagrangian. -/
theorem exists_range_top_not_isLagrangian :
    ∃ M : Cobordism 1 1, LinearMap.range (firstHomologyMap M.top) = ⊤ ∧ ¬ M.IsLagrangian :=
  exists_turned_not_lagrangian (0 : Fin 1)

open HandleTwist Windings in
/-- The second condition does not suffice, and the whole homology of the bottom does not replace
its Lagrangian: the handlebody turned over is not Lagrangian, though its bottom fills the
homology. -/
theorem exists_map_top_not_isLagrangian :
    ∃ M : Cobordism 0 1, (surfaceLagrangian 0).map (firstHomologyMap M.top) = ⊥ ∧
      LinearMap.range (firstHomologyMap M.bottom) = ⊤ ∧ ¬ M.IsLagrangian := by
  obtain ⟨N, e, he⟩ := exists_capCobordism 1
  obtain ⟨M, e', -, hb⟩ := exists_turnedOver N
  have h0 := subsingleton_firstHomology_surface_zero
  obtain ⟨a, ha⟩ := exists_generator_handlebody_one
  let k : M.carrier ≃ₜ standardHandlebody 1 := e'.symm.trans e
  let K : C(M.carrier, standardHandlebody 1) := ⟨k, k.continuous⟩
  have hK : Function.Bijective (firstHomologyMap K) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso
      (singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1 k).hom
  have hb' : ∀ x, firstHomologyMap K (firstHomologyMap M.bottom x) =
      firstHomologyMap (handlebodyInclusion 1) x := fun x => by
    rw [← firstHomologyMap_comp_apply,
      show K.comp M.bottom = handlebodyInclusion 1 from ContinuousMap.ext fun p => Subtype.ext (by
        show (e (e'.symm (M.bottom p)) : Space) = p
        rw [hb, e'.symm_apply_apply]
        exact (he _).trans (add_sub_cancel_right (p : Space) vertical))]
  have ht : LinearMap.range (firstHomologyMap M.top) = ⊥ :=
    LinearMap.range_eq_bot.2 (LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero]; rfl)
  refine ⟨M, le_bot_iff.1 (LinearMap.map_le_range.trans ht.le), eq_top_iff.2 fun y _ => ?_,
    fun hL => ?_⟩
  · obtain ⟨n, hn⟩ := ha (firstHomologyMap K y)
    exact ⟨n • a, hK.1 ((hb' _).trans ((map_zsmul _ n a).trans hn))⟩
  · obtain ⟨x, hx, h⟩ : firstHomologyMap M.bottom (parallelClass (0 : Fin 1)) ∈
        (surfaceLagrangian 1).map (firstHomologyMap M.bottom) := by
      rw [← sup_bot_eq ((surfaceLagrangian 1).map _), ← ht, hL.1]
      trivial
    have hp : parallelClass (0 : Fin 1) ∈ surfaceLagrangian 1 :=
      (hb' _).symm.trans ((congrArg _ h.symm).trans ((hb' x).trans hx))
    have h1 := winding_alongMap_eq_zero 0 hp
    rw [along_parallelClass, if_pos rfl] at h1
    norm_num at h1

/-- The handlebody is Lagrangian from `F₁` to `F₀`, though its bottom together with the top
Lagrangian does not fill the homology. -/
theorem exists_cap_isLagrangian :
    ∃ M : Cobordism 1 0, M.IsLagrangian ∧
      LinearMap.range (firstHomologyMap M.bottom) ⊔
        (surfaceLagrangian 1).map (firstHomologyMap M.top) ≠ ⊤ :=
  exists_lagrangian_cap

/-- A Lagrangian cobordism from `F₀` to `F₁` whose bottom Lagrangian is not carried into the top
one: the inclusion of the second condition goes one way. -/
theorem exists_cup_isLagrangian :
    ∃ M : Cobordism 0 1, M.IsLagrangian ∧
      ¬ (surfaceLagrangian 1).map (firstHomologyMap M.bottom) ≤
        (surfaceLagrangian 0).map (firstHomologyMap M.top) :=
  exists_lagrangian_cup

/-- Composites of Lagrangian cobordisms are Lagrangian, and being Lagrangian is kept by
equivalence. -/
theorem isLagrangian_laws {M : Cobordism g h} {N : Cobordism h f} {P Q : Cobordism g f}
    (hM : M.IsLagrangian) (hN : N.IsLagrangian) (hP : Cobordism.IsComposite M N P)
    (e : P.Equivalent Q) : Q.IsLagrangian :=
  (hM.of_isComposite hP hN).of_equivalent e

/-- The products give classes of Lagrangian cobordisms. -/
theorem nonempty_lagrangianClass (g : ℕ) : Nonempty (LagrangianClass g g) :=
  ⟨⟨Quot.mk _ (Cobordism.identity g), _, rfl, Cobordism.isLagrangian_identity g⟩⟩

/-- There are Lagrangian classes from `F₁` to itself, and classes which differ. -/
theorem exists_lagrangianClass_and_classes_ne :
    Nonempty (LagrangianClass 1 1) ∧ ∃ c d : CobordismClass 1 1, c ≠ d :=
  ⟨nonempty_lagrangianClass 1, exists_classes_ne⟩

/-- Every representative of a Lagrangian class is Lagrangian. -/
theorem isLagrangian_of_mk_eq {M : Cobordism g f} (l : LagrangianClass g f)
    (h : Quot.mk _ M = l.1) : M.IsLagrangian := by
  obtain ⟨N, hN, hL⟩ := l.2
  exact hL.of_equivalent (Cobordism.equivalent_of_mk_eq (hN.trans h.symm))

/-- Not every class is a class of Lagrangian cobordisms. -/
theorem exists_not_lagrangianClass :
    ∃ c : CobordismClass 1 1, ∀ l : LagrangianClass 1 1, l.1 ≠ c := by
  obtain ⟨M, -, hM⟩ := exists_range_top_not_isLagrangian
  refine ⟨Quot.mk _ M, fun l e => hM ?_⟩
  obtain ⟨N, hN, hL⟩ := l.2
  exact hL.of_equivalent (Cobordism.equivalent_of_mk_eq (hN.trans e))

/-- **The Lagrangian classes form a subcategory**: they contain the products, and a cobordism
composed of representatives of two of them gives a Lagrangian class. -/
theorem lagrangianClass_closed :
    (∀ g, ∃ l : LagrangianClass g g, l.1 = Quot.mk _ (Cobordism.identity g)) ∧
      ∀ (a : LagrangianClass g h) (b : LagrangianClass h f) {M : Cobordism g h} {N : Cobordism h f}
        {P : Cobordism g f}, Quot.mk _ M = a.1 → Quot.mk _ N = b.1 →
        Cobordism.IsComposite M N P → ∃ l : LagrangianClass g f, l.1 = Quot.mk _ P :=
  ⟨fun g => ⟨⟨_, _, rfl, Cobordism.isLagrangian_identity g⟩, rfl⟩, fun a b _ _ P hM hN hP =>
    ⟨⟨_, P, rfl, (isLagrangian_of_mk_eq a hM).of_isComposite hP (isLagrangian_of_mk_eq b hN)⟩,
      rfl⟩⟩

/-- **A mapping cylinder gives a Lagrangian class exactly when the homeomorphism carries the
Lagrangian into itself**, and the twist of a handle gives one other than that of the product. -/
theorem lagrangianClass_cylinders :
    (∀ {g : ℕ} {φ : standardSurface g ≃ₜ standardSurface g} (hφ : FixesRim φ),
      (∃ l : LagrangianClass g g, l.1 = Quot.mk _ (Cobordism.mappingCylinder φ hφ)) ↔
        (surfaceLagrangian g).map
            (firstHomologyMap (φ : C(standardSurface g, standardSurface g))) ≤
          surfaceLagrangian g) ∧
      ∀ {g : ℕ} (_ : Fin g), ∃ l : LagrangianClass g g,
        l.1 ≠ Quot.mk _ (Cobordism.identity g) := by
  refine ⟨fun hφ => ⟨fun ⟨l, hl⟩ => (Cobordism.isLagrangian_mappingCylinder_iff hφ).1
      (isLagrangian_of_mk_eq l hl.symm), fun h =>
    ⟨⟨_, _, rfl, (Cobordism.isLagrangian_mappingCylinder_iff hφ).2 h⟩, rfl⟩⟩, fun i => ?_⟩
  refine ⟨⟨_, _, rfl, (Cobordism.isLagrangian_mappingCylinder_iff (fixesRim_handleTwist i)).2
    (map_surfaceLagrangian_handleTwist i)⟩, fun h => firstHomologyMap_handleTwist_ne i ?_⟩
  exact ((Cobordism.equivalent_of_mk_eq h).trans
    Cobordism.equivalent_mappingCylinder_refl.symm).firstHomologyMap_eq

/-- The classes of homology cylinders are Lagrangian. -/
theorem exists_lagrangianClass_of_homologyCylinder {M : Cobordism g g}
    (hM : M.IsHomologyCylinder) : ∃ l : LagrangianClass g g, l.1 = Quot.mk _ M :=
  ⟨⟨_, M, rfl, by rw [LinearMap.range_eq_top.2 hM.1.2]; exact sup_top_eq _, by rw [hM.2.2]⟩, rfl⟩

end FiniteTypeFoundations.CobordismSanity

end
