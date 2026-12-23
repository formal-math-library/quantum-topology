/-
Strands of a generating colour in the fillings of all surfaces, and finiteness.
-/
import Canon.DGGPR.StateSpace.Proofs.Presentation.Caps
import Canon.DGGPR.StateSpace.Proofs.Presentation.Lacking
import Canon.DGGPR.Proofs.Universal.Theory

/-!
# Generating colours and finiteness

When on every surface the vector of a filling in the universal construction is a multiple of that
of one with a strand of a colour `G` at a given point, the classes of fillings with such strands
span every quotient by the minimal kernel over the surfaces with projective points: lifts through
caps carry them there.  So the cap of a finger of colour `G` is surjective on the quotients, and
these are finite when those of the universal construction are.

## Main results

* `FieldTheoryResults.DGGPR.hasStrandAt_of_left`: strands of a first piece in a gluing with a cap.
* `FieldTheoryResults.DGGPR.surjective_map_capHom`: caps of fingers of colour `G` are surjective.
* `FieldTheoryResults.DGGPR.finite_space`: the quotients are finite.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory Set Manifold DGGPR DGGPR.Finger DGGPR.StateSpace
  DGGPR.Spanning DGGPR.Universal Canon Canon.SpinTQFT

noncomputable section

universe w v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R S : DecoratedSurface C} {G : C}

/-- **Strands of a first piece.** A strand of the first piece of a gluing with a cap is one of
the gluing. -/
theorem hasStrandAt_of_left {σ : Site S} {A : DecoratedCobordism R σ.surface}
    {X : DecoratedCobordism R S} (hg : A.IsGluing σ.cap X) {y : S.surface.carrier}
    (hA : A.HasStrandAt G y) : X.HasStrandAt G y := by
  obtain ⟨j₁, j₂, hj, -, hfig, -⟩ := hg
  obtain ⟨z, hz, -, hzc, rfl⟩ := hA.exists_mem_figure finite_empty
  have hmem := (hfig.ge (Or.inl (mem_image_of_mem
    (fun z => (⟨j₁ z.1, mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.1,
      mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j₁ z.1 z.2.2.1, z.2.2.2⟩ : Σ x : X.toBordismB.carrier,
        TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C)) hz))).1
  refine DecoratedCobordism.hasStrandAt_of_mem_figure hmem ?_
  have h₁ : j₁ z.1 ∈ connectedComponent (j₁ (A.toBordismB.outEnd y)) :=
    hj.continuous_left.image_connectedComponent_subset _ (mem_image_of_mem _ hzc)
  have h₂ : j₁ (A.toBordismB.outEnd y) = j₂ (σ.cap.toBordismB.inEnd y) :=
    (hj.eq_iff _ _).2 ⟨y, rfl, rfl⟩
  obtain ⟨ε, hε, he⟩ := hj.exists_outCollar
  have h₃ : j₂ (σ.cap.toBordismB.outEnd y) = X.toBordismB.outEnd y :=
    he (halfLineMk 0, y) (by simpa [halfLineMk] using hε)
  have h₄ : σ.cap.toBordismB.inEnd y ∈ connectedComponent (σ.cap.toBordismB.outEnd y) := by
    show (BordismB.cylinder S.surface).inEnd y ∈
      connectedComponent ((BordismB.cylinder S.surface).outEnd y)
    rw [CGP.cylinder_inEnd_eq, CGP.cylinder_outEnd_eq]
    exact (isPreconnected_Icc.image (fun t => CGP.cylinderPoint S.surface t y)
      ((BordismB.cylinderDiffeomorph S.surface).symm.continuous.comp
        (continuous_projIcc.prodMk continuous_const)).continuousOn)
      |>.subset_connectedComponent
      (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
      (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
  have h₅ : j₂ (σ.cap.toBordismB.inEnd y) ∈ connectedComponent (X.toBordismB.outEnd y) :=
    h₃ ▸ hj.continuous_right.image_connectedComponent_subset _ (mem_image_of_mem _ h₄)
  exact connectedComponent_eq (h₂ ▸ h₅) ▸ h₁

variable {L : CobordismLaws C} {k : Type w} [Field k]
  {τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k}

/-- The minimal kernel over the surfaces with projective points. -/
abbrev pointedKernel (τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k) : FillingKernel (Cob L) k :=
  minimalKernel τ fun T : Cob L => HasProjectivePoints T.surface

/-- Every filling has the vector of a multiple of one with a strand of colour `G` at a point. -/
def HasInsertion (τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k) (G : C) : Prop :=
  ∀ (T : Cob L) (W : DecoratedCobordism DecoratedSurface.empty T.surface) (hW : W.IsAdmissible)
    (y : T.surface.surface.carrier),
    ∃ (W' : DecoratedCobordism DecoratedSurface.empty T.surface) (hW' : W'.IsAdmissible) (a : k),
      Space.vector τ (Cob.homMk (S := 𝟙_ (Cob L)) W hW) =
        a • Space.vector τ (Cob.homMk (S := 𝟙_ (Cob L)) W' hW') ∧ W'.HasStrandAt G y

/-- The classes of the fillings with a strand of colour `G` at a point. -/
def strandClasses (τ : (𝟙_ (Cob L) ⟶ 𝟙_ (Cob L)) → k) (G : C) (T : Cob L)
    (y : T.surface.surface.carrier) :
    Set ((pointedKernel τ).Space T) :=
  {v | ∃ (W : DecoratedCobordism DecoratedSurface.empty T.surface) (hW : W.IsAdmissible),
    W.HasStrandAt G y ∧ (pointedKernel τ).classOf (Cob.homMk (S := 𝟙_ (Cob L)) W hW) = v}

/-- **Strands of the colour of an insertion span.** -/
theorem span_strandClasses (hins : HasInsertion τ G)
    (hpair : ∀ (S : DecoratedSurface C) (x : S.surface.carrier),
      ∃ P : SitePair S, ∀ A, (P.site false A).spot.pt ∈ connectedComponent x)
    (T : Cob L) (y : T.surface.surface.carrier) :
    Submodule.span k (strandClasses τ G T y) = ⊤ := by
  obtain ⟨T⟩ := T
  induction hn : lackingCount T using Nat.strong_induction_on generalizing T with | _ n ih => ?_
  refine eq_top_iff.2 (FillingKernel.span_classOf.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  by_cases hT : HasProjectivePoints T
  · obtain ⟨W, hW, rfl⟩ := Cob.exists_homMk x
    obtain ⟨W', hW', a, ha, hs⟩ := hins _ W hW y
    have h : (pointedKernel τ).classOf (Cob.homMk (S := 𝟙_ (Cob L)) W hW) =
        a • (pointedKernel τ).classOf (Cob.homMk (S := 𝟙_ (Cob L)) W' hW') :=
      (bijective_toUniversal (τ := τ) (P := fun T : Cob L => HasProjectivePoints T.surface)
        (X := (⟨T⟩ : Cob L)) hT).1 (by simpa using ha)
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨W', hW', hs, rfl⟩)
  obtain ⟨c, hc⟩ := exists_lacking_point (mt hasProjectivePoints_iff.2 hT)
  obtain ⟨P, hP⟩ := hpair T c
  obtain ⟨⟨b, A⟩, F, rfl⟩ := P.exists_lift (Q := 𝟙_ (Cob L)) (fun z => isEmptyElim
    (α := (DecoratedSurface.empty : DecoratedSurface C).surface.carrier) z) x
  rw [← FillingKernel.map_classOf]
  have htop := ih _ (hn ▸ P.lackingCount_under_lt b A.property hc hP) (P.site b A.obj).surface y rfl
  refine (?_ : Submodule.map (FillingKernel.map (P.cap (b, A))) ⊤ ≤ _)
    (Submodule.mem_map_of_mem Submodule.mem_top)
  rw [← htop, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨W, hW, hs, rfl⟩, rfl⟩
  refine Submodule.subset_span ?_
  set N : {M : DecoratedCobordism (P.site b A.obj).surface T // M.IsAdmissible} :=
    ⟨(P.site b A.obj).cap, (P.site b A.obj).isAdmissible_cap⟩
  refine ⟨(Cob.glue ⟨W, hW⟩ N).1, (Cob.glue ⟨W, hW⟩ N).2,
    hasStrandAt_of_left (Cob.isGluing_glue ⟨W, hW⟩ N) hs, ?_⟩
  rw [FillingKernel.map_classOf]
  exact congrArg _ (Cob.homMk_comp (S := 𝟙_ (Cob L)) (T := P.under (L := L) (b, A))
    (U := (⟨T⟩ : Cob L)) hW N.2 _ (Cob.isGluing_glue ⟨W, hW⟩ N)).symm

/-- **Caps of fingers of the colour of an insertion are surjective** on the quotients. -/
theorem surjective_map_capHom (hins : HasInsertion τ G)
    (hpair : ∀ (S : DecoratedSurface C) (x : S.surface.carrier),
      ∃ P : SitePair S, ∀ A, (P.site false A).spot.pt ∈ connectedComponent x)
    (σ : Site S) (hσ : σ.spot.colour = G) :
    Function.Surjective (FillingKernel.map (K := pointedKernel τ) (capHom (L := L) σ)) := by
  refine LinearMap.range_eq_top.1 (eq_top_iff.2
    ((span_strandClasses hins hpair ⟨S⟩ σ.spot.pt).ge.trans (Submodule.span_le.2 ?_)))
  rintro _ ⟨W, hW, hs, rfl⟩
  obtain ⟨z, hz⟩ := exists_comp_capHom (L := L) σ W hW (hσ.symm ▸ hs)
  exact ⟨(pointedKernel τ).classOf z,
    (FillingKernel.map_classOf _ _).trans (congrArg _ hz)⟩

/-- **The quotients are finite** when the spaces of the universal construction are. -/
theorem finite_space (hins : HasInsertion τ G) (hG : Projective G)
    (hpair : ∀ (S : DecoratedSurface C) (x : S.surface.carrier),
      ∃ P : SitePair S, ∀ A, (P.site false A).spot.pt ∈ connectedComponent x)
    (hfin : ∀ T : Cob L, HasProjectivePoints T.surface → Module.Finite k (Space τ T))
    (T : Cob L) : Module.Finite k ((pointedKernel τ).Space T) := by
  obtain ⟨T⟩ := T
  induction hn : lackingCount T using Nat.strong_induction_on generalizing T with | _ n ih => ?_
  by_cases hT : HasProjectivePoints T
  · have := hfin (⟨T⟩ : Cob L) hT
    exact Module.Finite.equiv (LinearEquiv.ofBijective _ (bijective_toUniversal (τ := τ)
      (P := fun T : Cob L => HasProjectivePoints T.surface) (X := (⟨T⟩ : Cob L)) hT)).symm
  obtain ⟨c, hc⟩ := exists_lacking_point (mt hasProjectivePoints_iff.2 hT)
  obtain ⟨P, hP⟩ := hpair T c
  have := ih _ (hn ▸ P.lackingCount_under_lt false hG hc hP) (P.site false G).surface rfl
  exact Module.Finite.of_surjective _
    (surjective_map_capHom hins hpair (P.site false G) (P.colour_site false G))

end FieldTheoryResults.DGGPR

end
