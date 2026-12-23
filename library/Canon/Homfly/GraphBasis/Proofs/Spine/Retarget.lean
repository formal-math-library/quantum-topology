/-
The spine bases of diffeomorphic decorated surfaces.
-/
import Canon.DGGPR.GraphFunctor
import Canon.DGGPR.Proofs.Operations
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.Homfly.GraphBasis.Proofs.Spine.Interface
import Canon.Homfly.GraphBasis.Proofs.SpineVectors
import Canon.Lemmas.DGGPR.EmptyCobordism
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Spine bases and diffeomorphisms of surfaces

A functor on all decorated cobordisms gives cobordisms that differ in the weight alone
proportional images, and mapping cylinders invertible ones.  So whether the colourings of the
spines of a surface give bases does not depend on the Lagrangian subspace and passes along
diffeomorphisms that carry the marked points.

## Main results

* `SkeinStructure.GraphBasis.exists_map_eq_smul`.
* `SkeinStructure.GraphBasis.bijective_map_of_isMappingCylinder`.
* `SkeinStructure.GraphBasis.hasSpineBases_of_diffeomorph`.
-/

open BordismB CategoryTheory MonoidalCategory DGGPR Set

noncomputable section

universe w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- An endomorphism of the space of the empty surface is a scalar. -/
theorem exists_eq_smul_id (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty)
    (f : obj DecoratedSurface.empty ⟶ obj DecoratedSurface.empty) :
    ∃ c : k, f = c • 𝟙 (obj DecoratedSurface.empty) := by
  refine ⟨(u.hom ≫ f ≫ u.inv).hom (1 : k), ?_⟩
  have h1 : u.hom ≫ f ≫ u.inv =
      (u.hom ≫ f ≫ u.inv).hom (1 : k) • 𝟙 (𝟙_ (ModuleCat.{w} k)) :=
    ModuleCat.hom_ext (LinearMap.ext_ring (mul_one _).symm)
  simpa using congrArg (fun g => u.inv ≫ g ≫ u.hom) h1

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Whiskering by the space of the empty surface is injective on morphisms. -/
theorem eq_of_whiskerRight_eq (u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty)
    {X Y : ModuleCat.{w} k} {A B : X ⟶ Y}
    (h : A ▷ obj DecoratedSurface.empty = B ▷ obj DecoratedSurface.empty) : A = B := by
  have h1 : ∀ F : X ⟶ Y, F =
      (ρ_ X).inv ≫ X ◁ u.hom ≫ F ▷ obj DecoratedSurface.empty ≫ Y ◁ u.inv ≫ (ρ_ Y).hom :=
    fun F => by
      rw [← Category.assoc (X ◁ u.hom), whisker_exchange, Category.assoc,
        whiskerLeft_hom_inv_assoc, MonoidalCategory.rightUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [h1 A, h1 B, h]

/-- **Cobordisms that differ only in the weight have proportional images.** -/
theorem exists_map_eq_smul (hfun : IsGraphFunctor obj map μ u) {S T : DecoratedSurface C}
    (M M' : DecoratedCobordism S T)
    (h : ({ M with weight := M'.weight } : DecoratedCobordism S T).IsDiffeomorphic M') :
    ∃ c : k, c ≠ 0 ∧ map M' = c • map M := by
  let E : ℤ → DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty := DecoratedCobordism.ofIsEmpty _ _
  have hE0 : map (E 0) = 𝟙 _ :=
    hfun.map_id _ _ (DecoratedCobordism.isMappingCylinder_ofIsEmpty _ _ _)
  set n := M'.weight - M.weight
  obtain ⟨c, hc⟩ := exists_eq_smul_id u (map (E n))
  obtain ⟨c', hc'⟩ := exists_eq_smul_id u (map (E (-n)))
  have hinv : (u.hom ≫ map (E n) ≫ map (E (-n)) ≫ u.inv).hom (1 : k) = 1 := by
    rw [← Category.assoc (map (E n)), ← hfun.map_comp _ _ (E (n + -n))
      (DecoratedCobordism.isGluing_ofIsEmpty _ _ _ n (-n)), add_neg_cancel, hE0, Category.id_comp,
      u.hom_inv_id]
    rfl
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [hc, zero_smul, Limits.zero_comp, Limits.comp_zero] at hinv
    exact zero_ne_one hinv
  set M₁ : DecoratedCobordism S T := { M with weight := M'.weight }
  obtain ⟨U, -, hU⟩ := DecoratedCobordism.exists_isDisjointUnion M (E n)
  have hU₁ : M₁.IsDisjointUnion (E 0) U := by
    obtain ⟨ψ, hψ, h1, h2, hw⟩ := hU
    refine ⟨ψ, hψ, h1, h2, hw.trans ?_⟩
    change M.weight + (M'.weight - M.weight) = M'.weight + 0
    ring
  have e1 := hfun.μ_natural M (E n) U hU
  have e2 := hfun.μ_natural M₁ (E 0) U hU₁
  rw [hE0, tensorHom_id] at e2
  rw [hc, ← e2, cancel_mono] at e1
  refine ⟨c, hc0, ?_⟩
  rw [← hfun.map_congr M₁ M' h]
  refine eq_of_whiskerRight_eq u ?_
  rw [← e1, MonoidalLinear.smul_whiskerRight, ← tensorHom_id, MonoidalCategory.tensorHom_def]
  simp [MonoidalLinear.whiskerLeft_smul]

open scoped Manifold ContDiff

/-- **A mapping cylinder has an invertible image.** -/
theorem bijective_map_of_isMappingCylinder (hfun : IsGraphFunctor obj map μ u)
    {S T : DecoratedSurface C} {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) {A : DecoratedCobordism S T}
    (hA : A.IsMappingCylinder f) : Function.Bijective (map A).hom := by
  have hm' : MarkedPoint.map f.symm '' T.marks = S.marks := by
    rw [← hm, image_image]
    refine (image_congr fun p _ => ?_).trans (image_id' S.marks)
    rw [← MarkedPoint.map_trans f f.symm p, f.self_trans_symm, MarkedPoint.map_refl]
  have hf' := Manifold.Orientation.Preserves.diffeomorph_symm hf
  obtain ⟨B, -, hB⟩ := DecoratedCobordism.exists_isMappingCylinder_of_image_marks f.symm hf' hm'
  have key : ∀ {R R' : DecoratedSurface C} {g : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R'.surface.carrier}
      {g' : R'.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ R.surface.carrier}
      (_ : R.surface.orientation.Preserves R'.surface.orientation g)
      (_ : MarkedPoint.map g '' R.marks = R'.marks) {P : DecoratedCobordism R R'}
      (_ : P.IsMappingCylinder g)
      (_ : R'.surface.orientation.Preserves R.surface.orientation g')
      (_ : MarkedPoint.map g' '' R'.marks = R.marks) {Q : DecoratedCobordism R' R}
      (_ : Q.IsMappingCylinder g') (_ : g.trans g' = Diffeomorph.refl _ _ _),
      ∃ c : k, c ≠ 0 ∧ ∀ x, (map Q).hom ((map P).hom x) = c • x := by
    intro R R' g g' hg hgm P hP hg' hgm' Q hQ he
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing P Q
    have hI := he ▸ DecoratedCobordism.IsMappingCylinder.of_isGluing hg hgm hP hg' hgm' hQ hX
    obtain ⟨c, hc, e⟩ := exists_map_eq_smul hfun ({ X with weight := 0 }) X
      (DecoratedCobordism.isDiffeomorphic_refl _)
    rw [hfun.map_id _ _ hI, hfun.map_comp P Q X hX] at e
    exact ⟨c, hc, fun x => by
      simpa using congrArg (fun F : obj R ⟶ obj R => F.hom x) e⟩
  obtain ⟨c, hc, h1⟩ := key hf hm hA hf' hm' hB f.self_trans_symm
  obtain ⟨d, hd, h2⟩ := key hf' hm' hB hf hm hA f.symm_trans_self
  refine ⟨fun x y e => smul_right_injective (obj S) hc ?_, fun y =>
    ⟨d⁻¹ • (map B).hom y, by rw [map_smul, h2, inv_smul_smul₀ hd]⟩⟩
  show c • x = c • y
  rw [← h1, ← h1, e]

variable [Preadditive C] [Linear k C] {ι : Type*} {V : ι → C}

/-- **Diffeomorphic surfaces have spine bases together.** -/
theorem hasSpineBases_of_diffeomorph (hfun : IsGraphFunctor obj map μ u)
    {S T : DecoratedSurface C} (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) (h : HasSpineBases map u V T) :
    HasSpineBases map u V S := by
  intro M hM
  obtain ⟨L, hL, g, rfl⟩ := exists_surfaceIso_withLagrangian f hf hm
  obtain ⟨A, -, hA⟩ := DecoratedCobordism.exists_isMappingCylinder_of_image_marks _ hf hm
  let push : DecoratedCobordism DecoratedSurface.empty S →
      DecoratedCobordism DecoratedSurface.empty T := fun N =>
    (N.retarget DecoratedSurface.empty.lagrangian DecoratedSurface.empty.isLagrangian L hL
      N.weight).relabelOut g
  -- the images of the vectors
  have hvec : ∀ N, ∃ c : k, c ≠ 0 ∧
      (map A).hom (fillingVector map u N) = c • fillingVector map u (push N) := by
    intro N
    obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing N A
    obtain ⟨n, hn⟩ := hX.exists_retarget N.weight 0 DecoratedSurface.empty.lagrangian
      DecoratedSurface.empty.isLagrangian L hL T.lagrangian T.isLagrangian
    have hd := ((DecoratedCobordism.IsMappingCylinder.gluing_right (g := g)
      (hA.retarget L hL T.lagrangian T.isLagrangian) hn).symm).withWeight X.weight
    obtain ⟨c, hc, e⟩ := exists_map_eq_smul hfun (push N) X hd
    refine ⟨c, hc, ?_⟩
    rw [hfun.map_comp N A X hX] at e
    simpa [fillingVector] using congrArg (fun F => F.hom (u.hom.hom (1 : k))) e
  have hspine : (push M).graph.IsSpine := by
    obtain ⟨e, he⟩ := IsSpine.exists_homeomorph hM
    refine IsSpine.of_legs hM (fun c => ⟨c, fun _ => rfl⟩) ?_
    have hpt : ∀ x, g.toDiffeomorph x ∈ MarkedPoint.pt '' T.marks ↔
        x ∈ MarkedPoint.pt '' S.marks := by
      intro x
      rw [← g.image_marks, image_image]
      exact ⟨fun ⟨p, hp, e⟩ => ⟨p, hp, g.toDiffeomorph.injective e⟩,
        fun ⟨p, hp, e⟩ => ⟨p, hp, congrArg g.toDiffeomorph e⟩⟩
    have hsupp : (push M).graph.support = M.graph.support :=
      DGGPR.CobordismGraph.support_relabelOut _ g
    refine ⟨((Homeomorph.refl _).subtype fun x => iff_of_eq (congrArg (x ∉ ·) hsupp)).trans
      (e.trans (Homeomorph.prodCongr (g.toDiffeomorph.toHomeomorph.subtype fun x =>
        not_congr (hpt x).symm) (Homeomorph.refl _))), fun x p hxp => ?_⟩
    have hp : g.toDiffeomorph.symm p.1 ∉ MarkedPoint.pt '' S.marks := fun e =>
      p.2 (by simpa using (hpt _).2 e)
    have h' := he ⟨x.1, hsupp ▸ x.2⟩ ⟨_, hp⟩ hxp
    show Prod.map _ _ (e _) = _
    refine (congrArg (Prod.map _ _) h').trans (Prod.ext (Subtype.ext ?_) rfl)
    exact g.toDiffeomorph.apply_symm_apply p.1
  obtain ⟨hspan, hcount⟩ := h (push M) hspine
  have hb := bijective_map_of_isMappingCylinder hfun hf hm hA
  let e : obj S ≃ₗ[k] obj T := LinearEquiv.ofBijective (map A).hom hb
  refine ⟨?_, hcount.trans e.finrank_eq.ge⟩
  rw [eq_top_iff]
  intro x _
  have hx : e x ∈ (Submodule.span k (spineVectors map u V M)).map e.toLinearMap := by
    have hle : Submodule.span k (spineVectors map u V (push M)) ≤
        (Submodule.span k (spineVectors map u V M)).map e.toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro v hv
      obtain ⟨c', φ, rfl⟩ := mem_iUnion.1 hv
      obtain ⟨c, hc, e'⟩ := hvec (M.recolour ⟨fun r => V (c'.1 r), φ⟩
          (eq_of_mem_edgeColourings c'.2))
      refine ⟨c⁻¹ • fillingVector map u (M.recolour ⟨fun r => V (c'.1 r), φ⟩
          (eq_of_mem_edgeColourings c'.2)),
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_iUnion.2 ⟨c', φ, rfl⟩)), ?_⟩
      show (map A).hom _ = _
      rw [map_smul, e', inv_smul_smul₀ hc]
      rfl
    exact hle (hspan ▸ Submodule.mem_top)
  obtain ⟨y, hy, he⟩ := hx
  exact e.injective he ▸ hy

end SkeinStructure.GraphBasis

end
