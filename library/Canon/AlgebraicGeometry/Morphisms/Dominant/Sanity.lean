import Canon.AlgebraicGeometry.Morphisms.Dominant

universe u

open CategoryTheory Limits TopologicalSpace

/-- Every nonempty open subset of an irreducible space is connected.
Checks `nt-def-irreducible-topological-space`. -/
theorem IrreducibleSpace.isConnected_of_isOpen_of_nonempty {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : IsConnected U :=
  IsIrreducible.isConnected
    ⟨hne, (IrreducibleSpace.isIrreducible_univ X).isPreirreducible.open_subset hU
      (Set.subset_univ U)⟩

namespace AlgebraicGeometry

/-- For quasi-compact `f`, schematic dominance agrees with Mathlib's
`IsSchemeTheoreticallyDominant` (trivial kernel ideal sheaf).
Checks `nt-def-scheme-theoretically-dominant-morphism`. -/
theorem isSchematicallyDominant_iff_of_quasiCompact {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] : IsSchematicallyDominant f ↔ IsSchemeTheoreticallyDominant f := by
  constructor
  · intro h
    refine ⟨Scheme.IdealSheafData.ext (funext fun U => ?_)⟩
    rw [f.ker_apply U]
    simpa using (RingHom.injective_iff_ker_eq_bot (f.app U).hom).1 (h U)
  · intro _ U
    exact f.app_injective U

/-- A schematically dominant morphism is dominant, with no quasi-compactness hypothesis.
Checks `nt-def-scheme-theoretically-dominant-morphism`. -/
theorem IsSchematicallyDominant.isDominant {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : IsSchematicallyDominant f) : IsDominant f := by
  refine ⟨dense_iff_inter_open.2 fun U hU ⟨y, hy⟩ => ?_⟩
  by_contra hempty
  let V : Y.Opens := ⟨U, hU⟩
  have hV : f ⁻¹ᵁ V = ⊥ :=
    eq_bot_iff.2 fun x hx => (hempty ⟨f x, hx, x, rfl⟩).elim
  have hsub : Subsingleton Γ(X, f ⁻¹ᵁ V) := by rw [hV]; infer_instance
  have h01 : (0 : Γ(Y, V)) = 1 := hf V (Subsingleton.elim _ _)
  have := congrArg (Y.presheaf.germ V y hy).hom h01
  rw [map_zero, map_one] at this
  exact zero_ne_one this

/-- The closed immersion `Spec 𝔽₂ → Spec ℤ/4` (a homeomorphism, hence dominant) is not
schematically dominant: on global sections it is `ℤ/4 → 𝔽₂`, which kills `2`.
Checks `nt-def-scheme-theoretically-dominant-morphism`. -/
theorem not_isSchematicallyDominant_spec_zmod_four :
    ¬ IsSchematicallyDominant
      (Spec.map (CommRingCat.ofHom (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)))) := by
  intro h
  set φ := CommRingCat.ofHom (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2))
  have hinj : Function.Injective ((Scheme.ΓSpecIso (.of (ZMod 4))).hom ≫ φ) := by
    rw [← Scheme.ΓSpecIso_naturality]
    simp only [CommRingCat.hom_comp, RingHom.coe_comp]
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of (ZMod 2))).hom).1.comp (h ⊤)
  have h2 : ((Scheme.ΓSpecIso (.of (ZMod 4))).hom ≫ φ)
      ((Scheme.ΓSpecIso (.of (ZMod 4))).inv 2) =
      ((Scheme.ΓSpecIso (.of (ZMod 4))).hom ≫ φ) ((Scheme.ΓSpecIso (.of (ZMod 4))).inv 0) := by
    simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply,
      Iso.inv_hom_id_apply, map_zero, φ, CommRingCat.hom_ofHom]
    decide
  have := congrArg (Scheme.ΓSpecIso (.of (ZMod 4))).hom (hinj h2)
  simp only [Iso.inv_hom_id_apply] at this
  exact absurd this (by decide)

/-- A Zariski open covering morphism is surjective (the images of the pieces cover `Y`).
Checks `nt-def-zariski-open-covering-morphism`. -/
theorem Scheme.Hom.IsZariskiOpenCovering.surjective {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : f.IsZariskiOpenCovering) : Surjective f := by
  obtain ⟨𝒰, e, rfl⟩ := hf
  infer_instance

/-- A Zariski open covering morphism is flat (it is a disjoint union of open immersions).
Checks `nt-def-zariski-open-covering-morphism`. -/
theorem Scheme.Hom.IsZariskiOpenCovering.flat {X Y : Scheme.{u}} {f : X ⟶ Y}
    (hf : f.IsZariskiOpenCovering) : Flat f := by
  obtain ⟨𝒰, e, rfl⟩ := hf
  infer_instance

/-- The identity of a scheme is a Zariski open covering morphism (the one-piece cover).
Checks `nt-def-zariski-open-covering-morphism`. -/
theorem Scheme.Hom.isZariskiOpenCovering_id (Y : Scheme.{u}) :
    Scheme.Hom.IsZariskiOpenCovering (𝟙 Y) := by
  let 𝒰 : Scheme.OpenCover.{u} Y := Scheme.coverOfIsIso (P := @IsOpenImmersion) (𝟙 Y)
  exact ⟨𝒰, (coproductUniqueIso (β := PUnit.{u + 1}) 𝒰.X).symm, (Sigma.ι_desc 𝒰.f ⟨⟩).symm⟩

/-- A property that is Zariski-local at the target in Mathlib's sense is local on the base.
Checks `nt-def-local-on-the-base`. -/
theorem isLocalOnBase_of_isZariskiLocalAtTarget (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] : IsLocalOnBase P :=
  fun _ _ _ _ U hU => IsZariskiLocalAtTarget.iff_of_iSup_eq_top U hU

/-- For a property invariant under isomorphism, local on the base implies Mathlib's
`IsZariskiLocalAtTarget`. Checks `nt-def-local-on-the-base`. -/
theorem isZariskiLocalAtTarget_of_isLocalOnBase (P : MorphismProperty Scheme.{u})
    [P.RespectsIso] (hP : IsLocalOnBase P) : IsZariskiLocalAtTarget P := by
  refine IsZariskiLocalAtTarget.mk' (fun {X Y} f U hf => ?_)
    (fun f ι U hU H => (hP f ι U hU).2 H)
  let V : Option PUnit.{u + 1} → Y.Opens := fun o => o.elim ⊤ fun _ => U
  exact (hP f _ V (top_unique (le_iSup V none))).1 hf (some ⟨⟩)

/-- The property "the target is nonempty" is not local on the base: the empty family covers
the empty scheme.
Catalogue: nt-def-local-on-the-base. -/
theorem not_isLocalOnBase_nonempty_target :
    ¬ IsLocalOnBase.{u} (fun _ S _ => Nonempty S) := by
  intro h
  have hU : iSup (PEmpty.elim : PEmpty.{u + 1} → (∅ : Scheme.{u}).Opens) = ⊤ := by
    ext x; exact isEmptyElim x
  obtain ⟨x⟩ := (h (𝟙 (∅ : Scheme.{u})) PEmpty _ hU).2 fun i => i.elim
  exact isEmptyElim x

/-- `Spec (colim Aⱼ)` with its projections is a limit of the system `(Spec Aⱼ)` in schemes.
Checks `nt-con-inverse-limit-of-a-projective-system-of-schemes-with-affine`. -/
theorem Scheme.specColimitCone_isLimit {J : Type u} [SmallCategory J]
    (A : J ⥤ CommRingCat.{u}) : Nonempty (IsLimit (Scheme.specColimitCone A)) :=
  ⟨isLimitOfPreserves Scheme.Spec (colimit.isColimit A).op⟩

/-- The ring of global functions on the limit is the direct limit `lim→ Aⱼ` (Milne's `A∞`).
Checks `nt-con-inverse-limit-of-a-projective-system-of-schemes-with-affine`. -/
theorem Scheme.specColimitCone_Γ {J : Type u} [SmallCategory J] (A : J ⥤ CommRingCat.{u}) :
    Nonempty (Γ((Scheme.specColimitCone A).pt, ⊤) ≅ colimit A) :=
  ⟨Scheme.ΓSpecIso (colimit A)⟩

end AlgebraicGeometry

namespace TopologicalSpace.Opens

variable {S : Type*} [TopologicalSpace S] {ι : Type*} (U : ι → Opens S)

/-- If the `Sᵢ` cover `S`, the open covering morphism `⊔ Sᵢ → S` is surjective.
Checks `nt-con-open-covering-morphism-and-its-fiber-products`. -/
theorem sigmaCoverMap_surjective (hU : iSup U = ⊤) : Function.Surjective (sigmaCoverMap U) := by
  intro x
  have hx : x ∈ iSup U := hU ▸ Opens.mem_top x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
  exact ⟨⟨i, x, hi⟩, rfl⟩

/-- `⊔_{ij} S_{ij}` with `(p₁, p₂)` is the fibre product `S' ×_S S'`: the map to
`{(a, b) | π a = π b}` is a bijection.
Checks `nt-con-open-covering-morphism-and-its-fiber-products`. -/
theorem bijective_overlap_fiberProduct :
    Function.Bijective (fun q : Σ p, coverOverlap U p =>
      (⟨(overlapFst U q, overlapSnd U q), rfl⟩ :
        {x : (Σ i, U i) × (Σ i, U i) // sigmaCoverMap U x.1 = sigmaCoverMap U x.2})) := by
  constructor
  · rintro ⟨⟨i, j⟩, x⟩ ⟨⟨i', j'⟩, x'⟩ h
    have h1 : i = i' := congrArg (fun z => z.1.1.1) h
    have h2 : j = j' := congrArg (fun z => z.1.2.1) h
    have h3 : (x : S) = x' := congrArg (fun z => (z.1.1.2 : S)) h
    subst h1 h2
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext h3))
  · rintro ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, hab⟩
    have hab' : (a : S) = b := hab
    have hb : (a : S) ∈ U j := hab' ▸ b.2
    refine ⟨⟨(i, j), ⟨a, a.2, hb⟩⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hab'))

/-- The projections of the triple overlaps satisfy the simplicial identities
`p₁ ∘ p₁₂ = p₁ ∘ p₁₃`, `p₂ ∘ p₁₂ = p₁ ∘ p₂₃`, `p₂ ∘ p₁₃ = p₂ ∘ p₂₃`.
Checks `nt-con-open-covering-morphism-and-its-fiber-products`. -/
theorem tripleOverlap_simplicial :
    (overlapFst U).comp (tripleOverlapFstSnd U) = (overlapFst U).comp (tripleOverlapFstThd U) ∧
    (overlapSnd U).comp (tripleOverlapFstSnd U) = (overlapFst U).comp (tripleOverlapSndThd U) ∧
    (overlapSnd U).comp (tripleOverlapFstThd U) = (overlapSnd U).comp (tripleOverlapSndThd U) :=
  ⟨rfl, rfl, rfl⟩

end TopologicalSpace.Opens
