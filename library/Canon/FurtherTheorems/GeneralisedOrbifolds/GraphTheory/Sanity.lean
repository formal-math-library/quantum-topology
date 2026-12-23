/-
Tests for the orbifold graph theory.
-/
import Canon.DefectTQFT.Orbifold.ReshetikhinTuraev.Sanity
import Canon.Lemmas.DGGPR.Operations.Cylinder
import Canon.FurtherTheorems.GeneralisedOrbifolds.Foam.Sanity
import Canon.FurtherTheorems.GeneralisedOrbifolds.GraphTheory
import Canon.Models.FurtherTheorems.GeneralisedOrbifolds.PlainPart

/-!
# Tests for the orbifold graph theory

* The space of a surface is a quotient of those of its skeleta.  It lies in them, too, and the map
  of a bordism is the inclusion, followed by the value of any of its foams and the projection.
* Cylinders go to identities and glued bordisms to composites.
* An orbifold is determined by the datum and the theory up to exactly one monoidal isomorphism, and
  a scaled map breaks it.  The law about products speaks of all skeleta of a union made of two.
* The number of a closed bordism with a graph is that of each of its foams.  On bordisms without
  points it is that of the theory, so an orbifold is isomorphic only to theories with its anomaly.
* On surfaces without punctures and bordisms without graphs it is the closed orbifold.
* There is at most one isomorphism to a Reshetikhin–Turaev theory, and isomorphic theories have the
  same numbers.  The theories of the two roots of the dimension are not isomorphic.
* Values of foams: the 3-sphere for data on lines, and graphs over `ℤ/2`.
-/

noncomputable section

open BordismB CategoryTheory DGGPR MonoidalCategory DefectTQFT DefectTQFT.SpecialOrbifoldDatum
open TensorCat
open scoped Manifold

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds.GraphTheorySanity

section Isomorphisms

variable {k : Type v} [Field k] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] {F F' F'' : DecoratedSurface V → ModuleCat.{v} k}
  {m : ∀ {S S' : DecoratedSurface V}, DecoratedCobordism S S' → (F S ⟶ F S')}
  {μ : ∀ S S' : DecoratedSurface V, F S ⊗ F S' ≅ F (S.sum S')}
  {i : 𝟙_ (ModuleCat.{v} k) ≅ F DecoratedSurface.empty}
  {m' : ∀ {S S' : DecoratedSurface V}, DecoratedCobordism S S' → (F' S ⟶ F' S')}
  {μ' : ∀ S S' : DecoratedSurface V, F' S ⊗ F' S' ≅ F' (S.sum S')}
  {i' : 𝟙_ (ModuleCat.{v} k) ≅ F' DecoratedSurface.empty}
  {m'' : ∀ {S S' : DecoratedSurface V}, DecoratedCobordism S S' → (F'' S ⟶ F'' S')}
  {μ'' : ∀ S S' : DecoratedSurface V, F'' S ⊗ F'' S' ≅ F'' (S.sum S')}
  {i'' : 𝟙_ (ModuleCat.{v} k) ≅ F'' DecoratedSurface.empty}

/-- Every theory is isomorphic to itself. -/
theorem isMonoidalIso_refl : IsMonoidalIso m μ i m μ i fun _ => Iso.refl _ where
  naturality _ := (Category.comp_id _).trans (Category.id_comp _).symm
  tensor _ _ := by simp
  unit := Category.comp_id _

/-- Isomorphisms have inverses. -/
theorem isMonoidalIso_symm {e : ∀ S, F S ≅ F' S} (h : IsMonoidalIso m μ i m' μ' i' e) :
    IsMonoidalIso m' μ' i' m μ i fun S => (e S).symm where
  naturality {S S'} M := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h.naturality M,
      Iso.inv_hom_id_assoc]
  tensor S S' := by
    rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h.tensor, tensorHom_comp_tensorHom_assoc]
    simp
  unit := by rw [Iso.symm_hom, Iso.comp_inv_eq, h.unit]

/-- Isomorphisms compose. -/
theorem isMonoidalIso_trans {e : ∀ S, F S ≅ F' S} {e' : ∀ S, F' S ≅ F'' S}
    (h : IsMonoidalIso m μ i m' μ' i' e) (h' : IsMonoidalIso m' μ' i' m'' μ'' i'' e') :
    IsMonoidalIso m μ i m'' μ'' i'' fun S => e S ≪≫ e' S where
  naturality M := by
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h.naturality, Category.assoc, h'.naturality,
      Category.assoc]
  tensor S S' := by
    simp only [Iso.trans_hom]
    rw [← Category.assoc, h.tensor, Category.assoc, h'.tensor, tensorHom_comp_tensorHom_assoc]
  unit := by rw [Iso.trans_hom, ← Category.assoc, h.unit, h'.unit]

/-- **Isomorphic theories have the same numbers** of closed bordisms with graphs. -/
theorem closed_eq {e : ∀ S, F S ≅ F' S} (h : IsMonoidalIso m μ i m' μ' i' e)
    (M : DecoratedCobordism (C := V) DecoratedSurface.empty DecoratedSurface.empty) :
    i.hom ≫ m M ≫ i.inv = i'.hom ≫ m' M ≫ i'.inv := by
  have hi : i.inv = (e _).hom ≫ i'.inv := by
    rw [← cancel_epi i.hom, Iso.hom_inv_id, ← Category.assoc, h.unit, Iso.hom_inv_id]
  rw [hi, ← Category.assoc (m M), h.naturality, Category.assoc, ← Category.assoc i.hom, h.unit]

variable [BraidedCategory V] [Preadditive V] [Linear k V] {θ : 𝟭 V ≅ 𝟭 V} {r r' : k}

/-- **At most one isomorphism** leads to a Reshetikhin–Turaev theory, as the vectors of the bordisms
with graphs span its spaces. -/
theorem isMonoidalIso_unique (Z : RTTheory k θ r) {e e' : ∀ S, F S ≅ Z.obj S}
    (h : IsMonoidalIso m μ i Z.map Z.μ Z.unit e) (h' : IsMonoidalIso m μ i Z.map Z.μ Z.unit e') :
    e = e' := by
  have key : ∀ {e : ∀ S, F S ≅ Z.obj S}, IsMonoidalIso m μ i Z.map Z.μ Z.unit e →
      ∀ {S : DecoratedSurface V} (M : DecoratedCobordism DecoratedSurface.empty S),
        (e S).inv.hom (fillingVector Z.map Z.unit M) = (i.hom ≫ m M).hom (1 : k) := by
    intro e he S M
    have h : (Z.unit.hom ≫ Z.map M) ≫ (e S).inv = i.hom ≫ m M := by
      rw [Iso.comp_inv_eq, Category.assoc, he.naturality, ← he.unit, Category.assoc]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) (1 : k)
  funext S
  refine Iso.ext_inv (ModuleCat.hom_ext (LinearMap.ext_on_range (RTTheoryTest.span_vector Z S)
    fun M => ?_))
  exact (key h M).trans (key h' M).symm

/-- **Theories that are not isomorphic**: those of the two square roots of the dimension. -/
theorem root_eq_of_isMonoidalIso [IsAlgClosed k] (Z : RTTheory k θ r) (Z' : RTTheory k θ r')
    {e : ∀ S, Z.obj S ≅ Z'.obj S} (h : IsMonoidalIso Z.map Z.μ Z.unit Z'.map Z'.μ Z'.unit e) :
    r = r' := by
  obtain ⟨⟨hθ, hS⟩, hr⟩ := RTTheoryTest.isModular_of_theory Z
  obtain ⟨-, hr'⟩ := RTTheoryTest.isModular_of_theory Z'
  have h0 := closed_eq h (ReshetikhinTuraev.GraphTQFTTest.voidSphere V 0)
  rw [ReshetikhinTuraev.GraphTQFTTest.map_voidSphere hθ hS hr Z.isGraphTQFT,
    ReshetikhinTuraev.GraphTQFTTest.map_voidSphere hθ hS hr' Z'.isGraphTQFT] at h0
  simpa using congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h0

end Isomorphisms

section Lines

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

variable (V) in
/-- The comparison of two theories that give the line to every surface: the first gives the number
`c ^ n` to every bordism of weight `n` and scales the unit by `b`, the second does so with `c'` and
`b'`. -/
def OnLines (c c' b b' : ℚˣ) : Prop :=
  ∃ e, IsMonoidalIso (V := V) (F := fun _ => ModuleCat.of ℚ ℚ) (F' := fun _ => ModuleCat.of ℚ ℚ)
    (fun M => (LinearEquiv.smulOfUnit (c ^ M.weight)).toModuleIso.hom)
    (fun _ _ => λ_ (𝟙_ (ModuleCat ℚ))) (LinearEquiv.smulOfUnit b).toModuleIso
    (fun M => (LinearEquiv.smulOfUnit (c' ^ M.weight)).toModuleIso.hom)
    (fun _ _ => λ_ (𝟙_ (ModuleCat ℚ))) (LinearEquiv.smulOfUnit b').toModuleIso e

/-- **Isomorphic theories on lines** have the same number on the bordisms of weight `1` and the same
unit. -/
theorem onLines_iff (c c' b b' : ℚˣ) : OnLines V c c' b b' ↔ c = c' ∧ b = b' := by
  let E : DecoratedSurface V := DecoratedSurface.empty
  constructor
  · rintro ⟨e, hn, hs, hu⟩
    have h0 : (e E).hom.hom (1 : ℚ) ≠ 0 := fun h =>
      one_ne_zero (((e E).toLinearEquiv.map_eq_zero_iff).1 h)
    have hw (n : ℤ) : ((c ^ n : ℚˣ) : ℚ) * (e E).hom.hom (1 : ℚ) =
        (c' ^ n : ℚˣ) * (e E).hom.hom (1 : ℚ) := by
      have h := congrArg (fun φ => φ.hom (1 : ℚ)) (hn (DecoratedCobordism.empty (C := V) n))
      refine Eq.trans ?_ h
      exact ((e E).hom.hom.map_smul ((c ^ n : ℚˣ) : ℚ) (1 : ℚ)).symm
    have h1 : (e E).hom.hom (1 : ℚ) = (e (E.sum E)).hom.hom (1 : ℚ) := by
      have hm : (E.sum E).marks = ∅ := FurtherTheory.GraphRestriction.marks_sum_eq_empty rfl rfl
      have h := congrArg (fun φ => φ.hom (1 : ℚ)) (hn (DecoratedCobordism.plain hm (S' := E) rfl
        (emptyBordism (E.sum E).surface E.surface) 0))
      have h' : (e E).hom.hom ((c ^ (0 : ℤ) : ℚˣ) • (1 : ℚ)) =
        (c' ^ (0 : ℤ) : ℚˣ) • (e (E.sum E)).hom.hom (1 : ℚ) := h
      rwa [zpow_zero, zpow_zero, one_smul, one_smul] at h'
    have h2 : (e (E.sum E)).hom.hom (1 : ℚ) =
        (e E).hom.hom (1 : ℚ) * (e E).hom.hom (1 : ℚ) := by
      have h' := congrArg (fun φ => φ.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) (hs E E)
      refine Eq.trans ?_ h'
      exact congrArg (e (E.sum E)).hom.hom (one_mul (1 : ℚ)).symm
    have h3 : (e E).hom.hom (1 : ℚ) = 1 :=
      mul_left_cancel₀ h0 ((h1.trans h2).symm.trans (mul_one _).symm)
    have h5 : (e E).hom.hom ((b : ℚ) * 1) = (b' : ℚ) * 1 := congrArg (fun φ => φ.hom (1 : ℚ)) hu
    refine ⟨Units.ext ?_, Units.ext ?_⟩
    · have := hw 1
      rwa [zpow_one, zpow_one, h3, mul_one, mul_one] at this
    · have := (e E).hom.hom.map_smul (b : ℚ) (1 : ℚ)
      rw [smul_eq_mul, smul_eq_mul, h5, h3, mul_one, mul_one] at this
      exact this.symm
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun _ => Iso.refl _, fun M => (Category.comp_id _).trans (Category.id_comp _).symm,
      fun S S' => by simp, by simp⟩

end Lines

section Orbifold

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ} {r : k}
  [MonoidalCategory D.CrossingObject] [BraidedCategory D.CrossingObject]
  [RightRigidCategory D.CrossingObject] {θ' : 𝟭 D.CrossingObject ≅ 𝟭 D.CrossingObject}
  {L : (CrossingObject.forget D).LaxMonoidal} {hL : D.IsCanonicalStructure θ' L}
  {Z : RTTheory k θ r}

/-- A map out of the space of a surface is determined by its values on the spaces of the skeleta. -/
theorem hom_ext (O : OrbifoldGraphTheory hL Z) {S : DecoratedSurface D.CrossingObject}
    {V : ModuleCat.{v} k} {f g : O.obj S ⟶ V} (h : ∀ G : Skeleton S, O.proj G ≫ f = O.proj G ≫ g) :
    f = g :=
  (O.existsUnique_desc S V (fun G => O.proj G ≫ g) fun I hI G G' t Γ hΓ =>
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ g) (O.isCocone_proj S I hI G G' t Γ hΓ))).unique h fun _ => rfl

variable (θ' L) in
/-- **Foams for the datum**: every surface has a skeleton, and every bordism with a graph has a
foamification between given skeleta of its ends. -/
def HasFoams : Prop :=
  (∀ S : DecoratedSurface D.CrossingObject, Nonempty (Skeleton S)) ∧
    ∀ {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S') (G : Skeleton S)
      (G' : Skeleton S'), ∃ t Γ, IsFoamification θ' L (G := G) (G' := G') M t Γ

/-- The space of a surface is a quotient of that of each skeleton. -/
theorem epi_proj (hF : HasFoams θ' L) (O : OrbifoldGraphTheory hL Z)
    {S : DecoratedSurface D.CrossingObject} (G : Skeleton S) : Epi (O.proj G) := by
  refine ⟨fun f g hfg => hom_ext O fun G' => ?_⟩
  obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
  obtain ⟨t, Γ, hΓ⟩ := hF.2 I G' G
  have h : _ ≫ O.proj G = O.proj G' := O.isCocone_proj S I hI G' G t Γ hΓ
  rw [← h, Category.assoc, hfg, Category.assoc]

/-- **Cylinders go to identities.** -/
theorem map_cylinder (hF : HasFoams θ' L) (O : OrbifoldGraphTheory hL Z)
    {S : DecoratedSurface D.CrossingObject} {I : DecoratedCobordism S S}
    (hI : I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _)) : O.map I = 𝟙 _ := by
  obtain ⟨G⟩ := hF.1 S
  have := epi_proj hF O G
  obtain ⟨t, Γ, hΓ⟩ := hF.2 I G G
  rw [← cancel_epi (O.proj G), O.proj_map I G G t Γ hΓ, O.isCocone_proj S I hI G G t Γ hΓ,
    Category.comp_id]

/-- **Inclusion, value, projection.**  When the maps `Ψ` of the foamified cylinders over a surface
depend on the skeleta alone and compose, as the source proves, the space of the surface also lies in
those of its skeleta, as the image of `Ψ`, and the map of a bordism is the inclusion, followed by
the value of any of its foams and by the projection. -/
theorem exists_inclusion (hF : HasFoams θ' L) (O : OrbifoldGraphTheory hL Z)
    {S : DecoratedSurface D.CrossingObject}
    {Ψ : ∀ G G' : Skeleton S, Z.obj G.surface ⟶ Z.obj G'.surface}
    (hΨ : ∀ I : DecoratedCobordism S S,
      I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) →
        ∀ G G' : Skeleton S, ForFoams θ' L Z.map I G G' (· = Ψ G G'))
    (hcomp : ∀ G G' G'', Ψ G G' ≫ Ψ G' G'' = Ψ G G'') :
    ∃ i : ∀ G : Skeleton S, O.obj S ⟶ Z.obj G.surface,
      (∀ G G', O.proj G ≫ i G' = Ψ G G') ∧ (∀ G, i G ≫ O.proj G = 𝟙 _) ∧
      ∀ {S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S') (G : Skeleton S)
        (G' : Skeleton S'), ForFoams θ' L Z.map M G G' fun Φ => O.map M = i G ≫ Φ ≫ O.proj G' := by
  choose i hi _ using fun G' => O.existsUnique_desc S _ (fun G => Ψ G G')
    fun I hI G G₁ t Γ hΓ => by
      rw [hΨ I hI G G₁ t Γ hΓ]
      exact hcomp G G₁ G'
  replace hi : ∀ G' G, O.proj G ≫ i G' = Ψ G G' := hi
  have h1 : ∀ G, i G ≫ O.proj G = 𝟙 _ := fun G => hom_ext O fun G₁ => by
    obtain ⟨I, -, hI⟩ := DecoratedCobordism.exists_isMappingCylinder_refl S
    obtain ⟨t, Γ, hΓ⟩ := hF.2 I G₁ G
    have h : _ ≫ O.proj G = O.proj G₁ := O.isCocone_proj S I hI G₁ G t Γ hΓ
    rw [hΨ I hI G₁ G t Γ hΓ] at h
    rw [← Category.assoc, hi, h, Category.comp_id]
  refine ⟨i, fun G G' => hi G' G, h1, fun M G G' t Γ hΓ => ?_⟩
  have h : O.map M = i G ≫ O.proj G ≫ O.map M := by rw [← Category.assoc, h1, Category.id_comp]
  exact h.trans (congrArg (i G ≫ ·) (O.proj_map M G G' t Γ hΓ))

/-- **Glued bordisms go to composites** along foams that are glued, too, if the weights of their
3-strata multiply. -/
theorem map_comp_of_isGluing (hF : HasFoams θ' L) (O : OrbifoldGraphTheory hL Z)
    {S S' S'' : DecoratedSurface D.CrossingObject} {G : Skeleton S} {G' : Skeleton S'}
    {G'' : Skeleton S''} {M : DecoratedCobordism S S'} {M' : DecoratedCobordism S' S''}
    {M'' : DecoratedCobordism S S''} {t t' t'' Γ Γ' Γ''}
    (h : IsFoamification θ' L (G := G) (G' := G') M t Γ)
    (h' : IsFoamification θ' L (G := G') (G' := G'') M' t' Γ')
    (h'' : IsFoamification θ' L (G := G) (G' := G'') M'' t'' Γ'')
    (hv : D.volumeFactor t'' = D.volumeFactor t * D.volumeFactor t')
    (hg : (⟨M.toBordismB, Γ, M.weight⟩ : DecoratedCobordism G.surface G'.surface).IsGluing
      (⟨M'.toBordismB, Γ', M'.weight⟩ : DecoratedCobordism G'.surface G''.surface)
      ⟨M''.toBordismB, Γ'', M''.weight⟩) :
    O.map M'' = O.map M ≫ O.map M' := by
  have := epi_proj hF O G
  have e : O.proj G ≫ O.map M = _ := O.proj_map M G G' t Γ h
  have e' : O.proj G' ≫ O.map M' = _ := O.proj_map M' G' G'' t' Γ' h'
  have e'' : O.proj G ≫ O.map M'' = _ := O.proj_map M'' G G'' t'' Γ'' h''
  rw [← cancel_epi (O.proj G), e'', reassoc_of% e, e', hv, Z.isGraphTQFT.1.map_comp _ _ _ hg]
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [mul_comm]

/-- **The maps are determined** by the maps from the spaces of the skeleta. -/
theorem map_comp_eq (hF : HasFoams θ' L) (O O' : OrbifoldGraphTheory hL Z)
    (j : ∀ S, O.obj S ⟶ O'.obj S) (hj : ∀ S (G : Skeleton S), O.proj G ≫ j S = O'.proj G)
    {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S') :
    O.map M ≫ j S' = j S ≫ O'.map M := by
  obtain ⟨G'⟩ := hF.1 S'
  refine hom_ext O fun G => ?_
  obtain ⟨t, Γ, hΓ⟩ := hF.2 M G G'
  rw [← Category.assoc, O.proj_map M G G' t Γ hΓ, Category.assoc, hj, ← Category.assoc, hj,
    O'.proj_map M G G' t Γ hΓ]

/-- A map of an orbifold that is not zero, scaled by a number other than `1`, is the map of no
orbifold with the same maps from the spaces of the skeleta. -/
theorem not_map_scaled (hF : HasFoams θ' L) (O O' : OrbifoldGraphTheory hL Z)
    (j : ∀ S, O.obj S ≅ O'.obj S) (hj : ∀ S (G : Skeleton S), O.proj G ≫ (j S).hom = O'.proj G)
    {S S' : DecoratedSurface D.CrossingObject} (M : DecoratedCobordism S S') (hM : O.map M ≠ 0)
    (c : k) (hc : c ≠ 1) : O'.map M ≠ (j S).inv ≫ (c • O.map M) ≫ (j S').hom := by
  intro h
  have e := map_comp_eq hF O O' (fun S => (j S).hom) hj M
  rw [h, Iso.hom_inv_id_assoc, Linear.smul_comp] at e
  have e' : (1 - c) • O.map M = 0 := by
    rw [← cancel_mono (j S').hom, Linear.smul_comp, sub_smul, one_smul, ← e, sub_self,
      Limits.zero_comp]
  exact hM ((smul_eq_zero.1 e').resolve_left (sub_ne_zero.2 hc.symm))

omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalCategory D.CrossingObject]
  [BraidedCategory D.CrossingObject] [RightRigidCategory D.CrossingObject] in
/-- The empty surface has no points in any skeleton. -/
theorem surface_empty (G : Skeleton (D := D) DecoratedSurface.empty) :
    DecoratedSurface.empty = G.surface := by
  have h : G.surface.marks = ∅ := Set.eq_empty_of_forall_notMem fun p _ => Empty.elim p.pt
  generalize hX : G.surface = X at h
  obtain ⟨E, m, hm, hm'⟩ := X
  obtain rfl : ExtendedSurface.empty = E := congrArg DecoratedSurface.toExtendedSurface hX
  obtain rfl : m = ∅ := h
  rfl

/-- **The number of a closed bordism** with a graph is that of each of its foams. -/
theorem unit_map_closed (O : OrbifoldGraphTheory hL Z)
    (M : DecoratedCobordism (C := D.CrossingObject) DecoratedSurface.empty DecoratedSurface.empty)
    (G G' : Skeleton (D := D) DecoratedSurface.empty) (h : DecoratedSurface.empty = G.surface)
    (h' : DecoratedSurface.empty = G'.surface) :
    ForFoams θ' L Z.map M G G' fun Ψ => O.unit.hom ≫ O.map M ≫ O.unit.inv =
      Z.unit.hom ≫ eqToHom (congrArg Z.obj h) ≫ Ψ ≫ eqToHom (congrArg Z.obj h'.symm) ≫
        Z.unit.inv := by
  intro t Γ hΓ
  have e : O.proj G' ≫ O.unit.inv = eqToHom (congrArg Z.obj h'.symm) ≫ Z.unit.inv := by
    rw [Iso.comp_inv_eq, O.proj_unit G' h']
    simp
  rw [O.proj_unit G h]
  simp only [Category.assoc]
  rw [reassoc_of% O.proj_map M G G' t Γ hΓ, e]

omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalCategory D.CrossingObject]
  [BraidedCategory D.CrossingObject] [RightRigidCategory D.CrossingObject] in
/-- **A skeleton of a union that is made of two** has the points of the two, however the vertices of
the parts are numbered against each other.  So the law about products speaks of all of them. -/
theorem sum_surface {S S' : DecoratedSurface D.CrossingObject} (G : Skeleton S) (G' : Skeleton S')
    (H : Skeleton (S.sum S'))
    (hH : ∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) H.triangulation
      G.triangulation G'.triangulation a b) : G.surface.sum G'.surface = H.surface := by
  obtain ⟨a, b, hH⟩ := hH
  refine sum_surfaceWithPunctures hH (fun s F h h' => congrArg lineWith (Option.ext fun X => ?_))
    fun s F h h' => congrArg lineWith (Option.ext fun X => ?_)
  · have hs : dualPuncture H.triangulation s X = (dualPuncture G.triangulation F X).inl :=
      dualPuncture_eq_inl h h' X
    refine (FoamSanity.mem_puncture_iff H).trans ⟨fun hX => ?_, fun hX => hs ▸
      Or.inl ⟨_, (FoamSanity.mem_puncture_iff G).1 hX, rfl⟩⟩
    obtain ⟨q, hq, e⟩ | ⟨q, -, e⟩ := hs ▸ hX
    · obtain ⟨F', X', hX', rfl⟩ := G.marks_eq.le hq
      obtain rfl := triangleLine_zero_injective (Sum.inl_injective (congrArg MarkedPoint.pt e))
      obtain rfl : X' = X := congrArg MarkedPoint.colour e
      exact hX'
    · exact (Sum.inr_ne_inl (congrArg MarkedPoint.pt e)).elim
  · have hs : dualPuncture H.triangulation s X = (dualPuncture G'.triangulation F X).inr :=
      dualPuncture_eq_inr h h' X
    refine (FoamSanity.mem_puncture_iff H).trans ⟨fun hX => ?_, fun hX => hs ▸
      Or.inr ⟨_, (FoamSanity.mem_puncture_iff G').1 hX, rfl⟩⟩
    obtain ⟨q, -, e⟩ | ⟨q, hq, e⟩ := hs ▸ hX
    · exact (Sum.inl_ne_inr (congrArg MarkedPoint.pt e)).elim
    · obtain ⟨F', X', hX', rfl⟩ := G'.marks_eq.le hq
      obtain rfl := triangleLine_zero_injective (Sum.inr_injective (congrArg MarkedPoint.pt e))
      obtain rfl : X' = X := congrArg MarkedPoint.colour e
      exact hX'

omit [MonoidalPreadditive C] [MonoidalLinear k C] [MonoidalCategory D.CrossingObject]
  [BraidedCategory D.CrossingObject] [RightRigidCategory D.CrossingObject] in
/-- Two skeleta make one of the union. -/
theorem exists_skeleton_sum {S S' : DecoratedSurface D.CrossingObject} (G : Skeleton S)
    (G' : Skeleton S') : ∃ H : Skeleton (S.sum S'),
      ∃ a b, OrderedTriangulation.IsSum (X := S.surface) (Y := S'.surface) H.triangulation
        G.triangulation G'.triangulation a b := by
  let σ : OrderedTriangulation (S.sum S').surface :=
    SumModel.sum (X := S.surface) (Y := S'.surface) G.triangulation G'.triangulation
  have hσ := SumModel.isSum (X := S.surface) (Y := S'.surface) G.triangulation G'.triangulation
  obtain ⟨e, hl, hr⟩ := OrderedTriangulation.IsSum.exists_equiv (S := S.surface) (S' := S'.surface)
    (σ := σ) hσ
  refine ⟨⟨σ, fun s => Sum.elim G.puncture G'.puncture (e.symm s), ?_⟩, _, _, hσ⟩
  have hl' := fun F (X : D.CrossingObject) => dualPuncture_eq_inl (hl F).1 (hl F).2 X
  have hr' := fun F (X : D.CrossingObject) => dualPuncture_eq_inr (hr F).1 (hr F).2 X
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨F, X, hX, rfl⟩ := G.marks_eq.le hp
      exact ⟨e (Sum.inl F), X, by simpa using hX, (hl' F X).symm⟩
    · obtain ⟨F, X, hX, rfl⟩ := G'.marks_eq.le hp
      exact ⟨e (Sum.inr F), X, by simpa using hX, (hr' F X).symm⟩
  · rintro _ ⟨s, X, hX, rfl⟩
    obtain ⟨F | F, rfl⟩ := e.surjective s
    · rw [Equiv.symm_apply_apply] at hX
      exact Or.inl ⟨_, G.marks_eq.ge ⟨F, X, hX, rfl⟩, (hl' F X).symm⟩
    · rw [Equiv.symm_apply_apply] at hX
      exact Or.inr ⟨_, G'.marks_eq.ge ⟨F, X, hX, rfl⟩, (hr' F X).symm⟩

/-- **An orbifold is determined** by the datum and the theory up to exactly one isomorphism under
the spaces of the skeleta, and it is monoidal and natural. -/
theorem existsUnique_iso (hF : HasFoams θ' L) (O O' : OrbifoldGraphTheory hL Z) :
    ∃! j : ∀ S, O.obj S ≅ O'.obj S, (∀ S (G : Skeleton S), O.proj G ≫ (j S).hom = O'.proj G) ∧
      IsMonoidalIso O.map O.μ O.unit O'.map O'.μ O'.unit j := by
  choose j hj _ using fun S => O.existsUnique_desc S (O'.obj S) (fun G => O'.proj G)
    (O'.isCocone_proj S)
  choose i hi _ using fun S => O'.existsUnique_desc S (O.obj S) (fun G => O.proj G)
    (O.isCocone_proj S)
  replace hj : ∀ S (G : Skeleton S), O.proj G ≫ j S = O'.proj G := hj
  replace hi : ∀ S (G : Skeleton S), O'.proj G ≫ i S = O.proj G := hi
  refine ⟨fun S => ⟨j S, i S, hom_ext O fun G => ?_, hom_ext O' fun G => ?_⟩,
    ⟨hj, map_comp_eq hF O O' j hj, fun S S' => ?_, ?_⟩,
    fun l hl => funext fun S => Iso.ext (hom_ext O fun G => (hl.1 S G).trans (hj S G).symm)⟩
  · rw [← Category.assoc, hj, hi, Category.comp_id]
  · rw [← Category.assoc, hi, hj, Category.comp_id]
  · obtain ⟨G⟩ := hF.1 S
    obtain ⟨G'⟩ := hF.1 S'
    obtain ⟨H, hH⟩ := exists_skeleton_sum G G'
    have h := sum_surface G G' H hH
    have : Epi (O.proj G ⊗ₘ O.proj G') := (ModuleCat.epi_iff_surjective _).2
      (TensorProduct.map_surjective ((ModuleCat.epi_iff_surjective _).1 (epi_proj hF O G))
        ((ModuleCat.epi_iff_surjective _).1 (epi_proj hF O G')))
    rw [← cancel_epi (O.proj G ⊗ₘ O.proj G')]
    show _ ≫ (O.μ S S').hom ≫ j (S.sum S') = _ ≫ (j S ⊗ₘ j S') ≫ (O'.μ S S').hom
    rw [reassoc_of% O.proj_μ G G' H hH h, hj, tensorHom_comp_tensorHom_assoc, hj, hj,
      O'.proj_μ G G' H hH h]
  · obtain ⟨H⟩ := hF.1 DecoratedSurface.empty
    have h := surface_empty H
    show O.unit.hom ≫ j DecoratedSurface.empty = _
    rw [O.proj_unit H h, O'.proj_unit H h]
    simp only [Category.assoc, hj]

/-- **On a bordism without points** an orbifold has the number of the theory. -/
theorem unit_map_of_isEmpty (O : OrbifoldGraphTheory hL Z) (n : ℤ) :
    O.unit.hom ≫ O.map (DecoratedCobordism.empty n) ≫ O.unit.inv =
      Z.unit.hom ≫ Z.map (DecoratedCobordism.empty n) ≫ Z.unit.inv := by
  let W : BordismB (DecoratedSurface.empty (C := D.CrossingObject)).surface
    (DecoratedSurface.empty (C := D.CrossingObject)).surface := emptyBordism _ _
  have : IsEmpty W.carrier := inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)
  let τ : OrderedTriangulation ExtendedSurface.empty.surface := EmptyModel.triangulation _
  let G : Skeleton (D := D) DecoratedSurface.empty := plainSkeleton D rfl τ
  obtain ⟨t, hm, hm', hΓ, hv⟩ := exists_isRibbonisation_of_isEmpty D W τ τ
  have h := surface_empty G
  have e := unit_map_closed O (DecoratedCobordism.empty n) G G h h t _
    (isFoamification_plain rfl rfl
      (isRibbonDiagram_of_isEmpty hL rfl rfl n t) hΓ)
  have e' : eqToHom (congrArg Z.obj h) ≫ Z.map (DecoratedCobordism.plain hm hm' W n) =
      Z.map (DecoratedCobordism.empty n) ≫ eqToHom (congrArg Z.obj h) :=
    OrbifoldRTTheorySanity.eqToHom_comp_map_plain Z h hm W W HEq.rfl n
  have conj : ∀ {X : DecoratedSurface C} (h : DecoratedSurface.empty = X)
      (f : Z.obj X ⟶ Z.obj X) (g : Z.obj DecoratedSurface.empty ⟶ Z.obj DecoratedSurface.empty),
      eqToHom (congrArg Z.obj h) ≫ f = g ≫ eqToHom (congrArg Z.obj h) →
        Z.unit.hom ≫ eqToHom (congrArg Z.obj h) ≫ f ≫ eqToHom (congrArg Z.obj h.symm) ≫
          Z.unit.inv = Z.unit.hom ≫ g ≫ Z.unit.inv := by
    rintro _ rfl f g e
    obtain rfl : f = g := by simpa using e
    simp
  exact e.trans ((congrArg (fun f => Z.unit.hom ≫ eqToHom _ ≫ f ≫ eqToHom _ ≫ Z.unit.inv)
    ((congrArg (· • Z.map (DecoratedCobordism.plain hm hm' W n)) hv).trans (one_smul k _))).trans
      (conj h _ _ e'))

/-- **The anomaly.**  An orbifold is isomorphic only to theories with the anomaly `r / Δ` of the
theory that it is made from.  So the theory of `C_A` for the other square root is not isomorphic to
it. -/
theorem anomaly_eq [IsAlgClosed k] (O : OrbifoldGraphTheory hL Z) {s : k} (Z' : RTTheory k θ' s)
    {e : ∀ S, O.obj S ≅ Z'.obj S} (h : IsMonoidalIso O.map O.μ O.unit Z'.map Z'.μ Z'.unit e) :
    r / gaussSum k θ (-1) = s / gaussSum k θ' (-1) := by
  have h := (OrbifoldRTTheorySanity.map_empty_one Z).symm.trans
    ((unit_map_of_isEmpty O 1).symm.trans
      ((closed_eq h _).trans (OrbifoldRTTheorySanity.map_empty_one Z')))
  simpa using congrArg (fun f : 𝟙_ (ModuleCat.{v} k) ⟶ 𝟙_ (ModuleCat.{v} k) => f.hom (1 : k)) h

/-- **On the empty surface** the foamified cylinders give the identity, if a graph is read as a
power of its weight: compatible maps are the same for all skeleta. -/
theorem isCocone_empty_iff (hL : D.IsCanonicalStructure θ' L) (c : kˣ) {V : ModuleCat.{v} k}
    (g : Skeleton (D := D) DecoratedSurface.empty → (ModuleCat.of k k ⟶ V)) :
    IsCocone θ' L (F := fun _ => ModuleCat.of k k) (fun M => ((c ^ M.weight : kˣ) : k) • 𝟙 _)
      (S := DecoratedSurface.empty) g ↔ ∀ G G', g G = g G' := by
  have hid : (DecoratedCobordism.empty (C := D.CrossingObject) 0).IsMappingCylinder
      (Diffeomorph.refl _ (DecoratedSurface.empty (C := D.CrossingObject)).surface.carrier _) :=
    OrbifoldRTTheorySanity.isMappingCylinder_of_isEmpty _ rfl _
  have value : ∀ {x : k} {n : ℤ} (f : ModuleCat.of k k ⟶ V), x = 1 → n = 0 →
      (x • ((c ^ n : kˣ) : k) • 𝟙 (ModuleCat.of k k)) ≫ f = f := by
    rintro x n f rfl rfl
    simp
  constructor
  · intro h G G'
    let W : BordismB (DecoratedSurface.empty (C := D.CrossingObject)).surface
      (DecoratedSurface.empty (C := D.CrossingObject)).surface := emptyBordism _ _
    have : IsEmpty W.carrier := inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)
    rw [eq_plainSkeleton rfl G, eq_plainSkeleton rfl G']
    obtain ⟨t, hm, hm', hΓ, hv⟩ := exists_isRibbonisation_of_isEmpty D W
      G.triangulation G'.triangulation
    exact (h _ hid (plainSkeleton D rfl G.triangulation) (plainSkeleton D rfl G'.triangulation) t _
      (isFoamification_plain rfl rfl (isRibbonDiagram_of_isEmpty hL rfl rfl 0 t) hΓ)).symm.trans
        (value _ hv rfl)
  · intro h I hI G G' t Γ hΓ
    obtain ⟨ψ, -, -, hn⟩ := hI
    have : IsEmpty I.toBordismB.carrier := ψ.toEquiv.isEmpty
    have := isEmpty_vertices t.toTriangulation
    have hv : t.toTriangulation.numVertices = 0 :=
      (Fintype.card_fin _).symm.trans Fintype.card_eq_zero
    exact (value _ (DualGraphSanity.volumeFactor_of_isEmpty D hv) hn).trans (h G' G)

/-- **The part without punctures and graphs** is the closed orbifold of the theory, when the maps
`Ψ` of the foamified cylinders depend on the skeleta alone and compose, as the source proves. -/
theorem exists_isMonoidalIso_closed
    (hx : ∀ {S S' : BordismB.ExtendedSurface} (W : ExtendedBordismB S S')
      (τ : OrderedTriangulation S.surface) (τ' : OrderedTriangulation S'.surface)
      (t : BordismTriangulation W.toBordismB τ τ'),
      IsRibbonDiagram θ' L (plainBordism W) t (fun _ => ⟨D.T, D.bimodule⟩) (D.discLabel t)
        (D.pointLabel t))
    {Ψ : ∀ (S : BordismB.ExtendedSurface) (G G' : Skeleton (D := D) (.ofExtended S)),
      Z.obj G.surface ⟶ Z.obj G'.surface}
    (hΨ : ∀ (S : BordismB.ExtendedSurface)
      (I : DecoratedCobordism (C := D.CrossingObject) (.ofExtended S) (.ofExtended S)),
      I.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) → ∀ G G',
        ForFoams θ' L Z.map I G G' (· = Ψ S G G'))
    (hcomp : ∀ S G G' G'', Ψ S G G' ≫ Ψ S G' G'' = Ψ S G G'')
    (O' : OrbifoldRTTheory D Z) (O : OrbifoldGraphTheory hL Z) :
    ∃ e, OrbifoldRTTheory.IsMonoidalIso O'.map O'.μ O'.unit O.map O.μ O.unit e :=
  exists_isMonoidalIso_plain O' O hx Ψ hΨ hcomp

end Orbifold

section Values

open TensorCat.Pointed PointedLines SpecialDatumSanity

attribute [local instance] FrobeniusObj.instTensorUnit PointedLines.monoidal PointedLines.braided
  PointedLines.rigid

/-- The twist of the unit is the identity. -/
theorem twist_unit {k : Type*} [Field k] {G : Type u} [AddCommGroup G] (b : Bicharacter G k) (g : G)
    (c : kˣ) : (twist b g c).hom.app (𝟙_ (Cat b g c)) = 𝟙 _ :=
  PointedLines.ext' (congrArg Units.val (Pointed.Bicharacter.zero_left b 0))

/-- The 3-sphere of weight `3` without graph, on the dual of the boundary of the 4-simplex, has the
value `3 / 1024` if every graph is read as the weight of its bordism: the sheets have weight `2`, so
the Euler weights of the five 3-strata are `2⁻²`. -/
theorem forFoams_sphere {P : (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) → Prop}
    (h : ForFoams (twist Bicharacter.twoPow (0 : ℤ) (Units.mk0 2 two_ne_zero)) lax
      (F := fun _ => ModuleCat.of ℚ ℚ) (fun M => (M.weight : ℚ) • 𝟙 _)
      (DecoratedCobordism.plain (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) rfl rfl
        (BordismB.sphere 2) 3) (plainSkeleton _ rfl (EmptyModel.triangulation _))
      (plainSkeleton _ rfl (EmptyModel.triangulation _)) P) :
    P ((3 / 1024 : ℚ) • 𝟙 _) := by
  let D := pointedDatum Bicharacter.twoPow (0 : ℤ) (Units.mk0 2 two_ne_zero)
  obtain ⟨Γ, hΓ⟩ := SphereDual.exists_isRibbonisation_pointLabel D _ _
  refine (congrArg P ?_).mp (h SphereModel.bordism Γ (isFoamification_plain rfl rfl
    (FoamSanity.isRibbonDiagram_sphere canonical (twist_unit _ _ _) 3) hΓ))
  refine (congrArg (fun x : ℚ => x • ((3 : ℤ) : ℚ) • 𝟙 (ModuleCat.of ℚ ℚ))
    (volumeFactor_sphere _ _ _)).trans ?_
  rw [smul_smul]
  norm_num

/-- **Over `ℤ/2`** all foams of a graph whose coupons are `1` have the value `1`, if a graph is read
as the product of the numbers of its coupons. -/
theorem forFoams_eq_one {G : Type u} [AddCommGroup G] {b : Bicharacter G (ZMod 2)} {g : G}
    {c : (ZMod 2)ˣ} {S S' : DecoratedSurface (Cat b g c)} (M : DecoratedCobordism S S')
    (hM : IsOne (fun f : Arrow (Cat b g c) => scalar f.hom.1) M.graph.figure)
    (G₁ : Skeleton S) (G₂ : Skeleton S') :
    ForFoams (twist b g c) lax (F := fun _ => ModuleCat.of (ZMod 2) (ZMod 2))
      (fun M => (∏ i, scalar (M.graph.diagram.colouring.coupon i)) • 𝟙 _) M G₁ G₂ (· = 𝟙 _) := by
  intro t Γ hΓ
  have hu : ∀ u : (ZMod 2)ˣ, (u : ZMod 2) = 1 := by decide
  exact (congrArg₂ (fun x y : ZMod 2 => x • (y • 𝟙 (ModuleCat.of (ZMod 2) (ZMod 2)))) (hu _)
    (FoamSanity.prod_coupon_eq_one hΓ hM)).trans ((one_smul _ _).trans (one_smul _ _))

/-- **The number of the 3-sphere.** Where a graph acts on lines by the numbers on its coupons, the
3-sphere without graph has the value `1 / q` for the datum on a line `g` with the twist `q`,
whatever the weight `c` of a surface is. -/
theorem forFoams_sphere_coupon {G : Type} [AddCommGroup G] (b : Bicharacter G ℚ) (g : G) (c : ℚˣ)
    {P : (ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ) → Prop}
    (h : ForFoams (twist b g c) lax (F := fun _ => ModuleCat.of ℚ ℚ)
      (fun M => (∏ i, scalar (M.graph.diagram.colouring.coupon i)) • 𝟙 _)
      (DecoratedCobordism.plain (S := DecoratedSurface.empty) (S' := DecoratedSurface.empty) rfl rfl
        (BordismB.sphere 2) 0) (plainSkeleton _ rfl (EmptyModel.triangulation _))
      (plainSkeleton _ rfl (EmptyModel.triangulation _)) P) :
    P ((b.toFun g g : ℚ)⁻¹ • 𝟙 _) := by
  obtain ⟨Γ, hΓ⟩ := SphereDual.exists_isRibbonisation_pointLabel (pointedDatum b g c) _ _
  refine (congrArg P ?_).mp (h SphereModel.bordism Γ
    (isFoamification_plain rfl rfl (FoamSanity.isRibbonDiagram_sphere canonical
      (twist_unit b g c) 0) hΓ))
  refine (congrArg₂ (fun x y : ℚ => x • (y • 𝟙 (ModuleCat.of ℚ ℚ))) (volumeFactor_sphere b g c)
    ((prod_scalar_coupon hΓ).trans (congrArg₂ (· * ·) (prod_scalar_pointLabel_sphere b g c)
      (prod_scalar_discLabel_sphere b g c)))).trans ((smul_smul _ _ _).trans
        (congrArg (· • 𝟙 (ModuleCat.of ℚ ℚ)) ?_))
  have hc := c.ne_zero
  field_simp

end Values

end FurtherTheorems.GeneralisedOrbifolds.GraphTheorySanity

end
