import Canon.Lemmas.ComplementaryLemmas.EtalePush.AffineLift
import Canon.Lemmas.ComplementaryLemmas.EtalePush.CoverSections
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Direct images along integral morphisms

The direct image of étale sheaves along an integral morphism, for example a finite one, preserves
locally surjective maps (`isLocallySurjective_whiskerLeft`). For sheaves of abelian groups these are
the epimorphisms (`preservesEpimorphisms_etalePush`).

The reason: étale covers of a scheme that is integral over an affine scheme `V` have sections after
an étale base change of `V` (`exists_etale_comp_eq`).
-/

universe u

open CategoryTheory Limits Opposite

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace ComplementaryLemmas

open AlgebraicGeometry AlgebraicGeometry.Scheme StatementNotions.EtaleCohomology

/-- A map to an affine scheme lifts along a map of affine schemes if it does so on global
functions. -/
lemma exists_comp_eq_of_isAffine {N W U : Scheme.{u}} [IsAffine W] [IsAffine U] (π : W ⟶ U)
    (b : N ⟶ U) (γ : Γ(W, ⊤) →+* Γ(N, ⊤)) (h : γ.comp π.appTop.hom = b.appTop.hom) :
    ∃ m : N ⟶ W, m ≫ π = b := by
  refine ⟨N.toSpecΓ ≫ Spec.map (CommRingCat.ofHom γ) ≫ W.isoSpec.inv, ?_⟩
  have h' : π.appTop ≫ CommRingCat.ofHom γ = b.appTop := CommRingCat.hom_ext h
  rw [Category.assoc, Category.assoc, ← isoSpec_inv_naturality, ← Spec.map_comp_assoc, h',
    ← toSpecΓ_naturality_assoc, toSpecΓ_isoSpec_inv, Category.comp_id]

variable {X Y : Scheme.{u}}

/-- Let `U → V` be an integral morphism to an affine scheme and `W → U` an étale cover by an affine
scheme. Near every point of `V` there is an étale `V`-scheme over which the cover has a section. -/
theorem exists_etale_comp_eq {V U W : Scheme.{u}} [IsAffine V] [IsAffine W] (r : U ⟶ V)
    [IsIntegralHom r]
    (π : W ⟶ U) [Etale π] [Surjective π] (x : V) :
    ∃ (V' : Scheme.{u}) (e : V' ⟶ V), AlgebraicGeometry.Etale e ∧ x ∈ Set.range e ∧
      ∀ {N : Scheme.{u}} (a : N ⟶ V') (b : N ⟶ U), a ≫ e = b ≫ r → ∃ m : N ⟶ W, m ≫ π = b := by
  have : IsAffine U := isAffine_of_isAffineHom r
  let _ : Algebra Γ(V, ⊤) Γ(U, ⊤) := r.appTop.hom.toAlgebra
  let _ : Algebra Γ(U, ⊤) Γ(W, ⊤) := π.appTop.hom.toAlgebra
  have : Algebra.IsIntegral Γ(V, ⊤) Γ(U, ⊤) := ⟨r.isIntegral_app ⊤ (isAffineOpen_top V)⟩
  have : Algebra.Etale Γ(U, ⊤) Γ(W, ⊤) := HasRingHomProperty.appTop @Etale π inferInstance
  have : Module.FaithfullyFlat Γ(U, ⊤) Γ(W, ⊤) := by
    refine .of_comap_surjective fun p ↦ ?_
    obtain ⟨w, hw⟩ := π.surjective (U.isoSpec.inv p)
    refine ⟨W.isoSpec.hom w, ?_⟩
    refine (congrArg (fun k ↦ k w) (isoSpec_hom_naturality π)).trans ?_
    refine (congrArg U.isoSpec.hom hw).trans ?_
    exact congrArg (fun k ↦ k p) U.isoSpec.inv_hom_id
  obtain ⟨E, _, _, hE, ⟨p, hp⟩, ⟨φ⟩⟩ := exists_etale_algHom_tensor (A := Γ(V, ⊤)) Γ(U, ⊤) Γ(W, ⊤)
    (V.isoSpec.hom x)
  have hE' : AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(V, ⊤) E))) :=
    HasRingHomProperty.Spec_iff.2 (RingHom.etale_algebraMap.2 hE)
  refine ⟨Spec (.of E), Spec.map (CommRingCat.ofHom (algebraMap Γ(V, ⊤) E)) ≫ V.isoSpec.inv,
    inferInstance, ⟨p, ?_⟩, fun {N} a b hab ↦ ?_⟩
  · refine (congrArg V.isoSpec.inv hp).trans ?_
    exact congrArg (fun k ↦ k x) V.isoSpec.hom_inv_id
  · have h : r.appTop ≫ b.appTop =
        CommRingCat.ofHom (algebraMap Γ(V, ⊤) E) ≫ (ΓSpecIso (.of E)).inv ≫ a.appTop := by
      have hV : V.isoSpec.inv.appTop = (ΓSpecIso Γ(V, ⊤)).inv := by
        rw [← cancel_mono (ΓSpecIso Γ(V, ⊤)).hom, Iso.inv_hom_id, ← toSpecΓ_appTop,
          ← Hom.comp_appTop, toSpecΓ_isoSpec_inv, Hom.id_appTop]
      rw [ΓSpecIso_inv_naturality_assoc, ← Hom.comp_appTop, ← hab, Hom.comp_appTop,
        Hom.comp_appTop, hV, Category.assoc]
      rfl
    obtain ⟨ψ, hψ, -⟩ := exists_ringHom_tensorProduct b.appTop.hom
      ((ΓSpecIso (.of E)).inv ≫ a.appTop).hom (congrArg CommRingCat.Hom.hom h)
    refine exists_comp_eq_of_isAffine π b (ψ.comp φ.toRingHom) (RingHom.ext fun y ↦ ?_)
    exact (congrArg ψ (φ.commutes y)).trans (hψ y)

/-- The direct image of a locally surjective map along an integral morphism is locally
surjective. -/
theorem isLocallySurjective_whiskerLeft {C : Type*} [Category* C] {FC : C → C → Type*}
    {CC : C → Type u} [∀ a b, FunLike (FC a b) (CC a) (CC b)] [ConcreteCategory C FC] (q : Y ⟶ X)
    [IsIntegralHom q] [Y.smallEtaleTopology.HasSheafCompose (forget C)]
    {F G : Sheaf Y.smallEtaleTopology C} (f : F ⟶ G) [Sheaf.IsLocallySurjective f] :
    Presheaf.IsLocallySurjective X.smallEtaleTopology
      (Functor.whiskerLeft q.etaleBaseChange.op f.hom) := by
  refine ⟨fun {V} s ↦ (mem_smallEtaleTopology_iff _).2 fun x ↦ ?_⟩
  obtain ⟨V₀, hV₀, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  let V₁ : X.Etale := Etale.mk (V₀.ι ≫ V.hom)
  let i : V₁ ⟶ V := MorphismProperty.Over.homMk V₀.ι
  let U : Y.Etale := q.etaleBaseChange.obj V₁
  have : IsAffine V₁.left := hV₀
  let r : U.left ⟶ V₁.left := pullback.fst V₁.hom q
  have : IsIntegralHom r := MorphismProperty.pullback_fst V₁.hom q ‹_›
  have : IsAffine U.left := isAffine_of_isAffineHom r
  let s' : ToType (G.obj.obj (op (q.etaleBaseChange.obj V))) := s
  obtain ⟨W, π, hW, hπ, t, ht⟩ := exists_affine_lift f U (G.obj.map (q.etaleBaseChange.map i).op s')
  obtain ⟨V', e, he, ⟨x', hx'⟩, hlift⟩ := exists_etale_comp_eq r π.left ⟨x, hx⟩
  let V₂ : X.Etale := Etale.mk (e ≫ V₁.hom)
  let c : V₂ ⟶ V₁ := MorphismProperty.Over.homMk e
  obtain ⟨m, hm⟩ := hlift (pullback.fst V₂.hom q) (q.etaleBaseChange.map c).left
    (pullback.lift_fst _ _ _).symm
  let m' : q.etaleBaseChange.obj V₂ ⟶ W := MorphismProperty.Over.homMk m
    ((congrArg (fun k ↦ m ≫ k) (MorphismProperty.Over.w π)).symm.trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (fun k ↦ k ≫ U.hom) hm).trans
        (MorphismProperty.Over.w (q.etaleBaseChange.map c)))))
  have hm' : m' ≫ π = q.etaleBaseChange.map c := MorphismProperty.Over.Hom.ext hm
  refine ⟨V₂, c ≫ i, ⟨F.obj.map m'.op t, ?_⟩, x', congrArg V₀.ι hx'⟩
  refine (NatTrans.naturality_apply f.hom m'.op t).trans ?_
  rw [ht, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hm',
    ← Functor.map_comp]
  rfl

/-- The direct image of an epimorphism along an integral morphism is an epimorphism. -/
theorem epi_map_etalePush (q : Y ⟶ X) [IsIntegralHom q]
    {F G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}} (f : F ⟶ G) [Epi f] :
    Epi ((etalePush q).map f) := by
  have := (Sheaf.isLocallySurjective_iff_epi' _ f).2 ‹_›
  exact (Sheaf.isLocallySurjective_iff_epi' _ _).1 (isLocallySurjective_whiskerLeft q f)

/-- The direct image along an integral morphism preserves epimorphisms. -/
instance preservesEpimorphisms_etalePush (q : Y ⟶ X) [IsIntegralHom q] :
    (etalePush q).PreservesEpimorphisms where
  preserves f _ := epi_map_etalePush q f

end ComplementaryLemmas
