/-
Infinitesimal automorphisms of a torsor and sections of its adjoint bundle.
-/
import Canon.ClassicalLanglands.BunDeformation
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.AdjointPoint
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Fibred
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TorsorAction

/-!
# Infinitesimal automorphisms of a bundle

The point of the stack of bundles given by a torsor `E` on `X` has a trivial deformation over the
dual numbers.  If `X` is quasi-compact and quasi-separated, the infinitesimal automorphisms of
every such deformation are the global sections of `ad E`, acting by `p ↦ p (1 + ε s(p))`.

## Main results

* `ClassicalLanglands.Bun.nonempty_trivialDeformation`
* `ClassicalLanglands.Bun.exists_equiv_infinitesimalAut`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open WithConv HopfAlgebra
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k]

/-- Two maps to the point over `k` agree. -/
theorem eq_of_pointBase {W : Over (Spec (CommRingCat.of k))} (f g : W ⟶ pointBase k) : f = g :=
  Over.OverMorphism.ext ((Category.comp_id _).symm.trans
    ((Over.w f).trans ((Over.w g).symm.trans (Category.comp_id _))))

/-- The projection from the product with the point is an isomorphism. -/
instance (X : Over (Spec (CommRingCat.of k))) : IsIso (fst X (pointBase k)) :=
  ⟨lift (𝟙 X) (Over.homMk X.hom (Category.comp_id _)),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (eq_of_pointBase _ _), by simp⟩

variable {B : Scheme.{u}} {G X S S' : Over B} [GrpObj G]

/-- A torsor on `X × S` that maps cartesianly to `E` over the projection is `E × S`. -/
theorem isIso_lift_of_isPullback {E : SchemeTorsor G X} {T : SchemeTorsor G (X ⊗ S)}
    {ρ : T.tot ⟶ E.tot} (h : IsPullback ρ T.proj E.proj (fst X S)) (e : S ⟶ S') [IsIso e] :
    IsIso (lift ρ (T.proj ≫ snd X S ≫ e)) := by
  refine ⟨h.lift (fst E.tot S') (lift (fst _ _ ≫ E.proj) (snd _ _ ≫ CategoryTheory.inv e))
    (by simp), ?_, ?_⟩
  · apply h.hom_ext
    · simp
    · apply CartesianMonoidalCategory.hom_ext
      · simp [h.w]
      · simp
  · apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [reassoc_of% h.lift_snd (fst E.tot S')]

namespace Bun

section Point

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- The trivial deformation over the dual numbers of the point of a torsor exists. -/
theorem nonempty_trivialDeformation (E : SchemeTorsor G X) :
    Nonempty (TrivialDeformation (M := k) toBase (ofTorsor E)) := by
  let T : Bun X G := ⟨squareZeroBase k k, E.pullback (fst X (squareZeroBase k k))⟩
  let i : ofTorsor E ⟶ T :=
    { base := squareZeroPoint k k
      map := (SchemeTorsor.MapOver.ofPullback E _).lift
        (SchemeTorsor.MapOver.ofPullback E (fst X (pointBase k))) _ (whiskerLeft_fst _ _) }
  let r : T ⟶ ofTorsor E :=
    { base := squareZeroToPoint k k
      map := (SchemeTorsor.MapOver.ofPullback E _).lift
        (SchemeTorsor.MapOver.ofPullback E (fst X (squareZeroBase k k))) _ (whiskerLeft_fst _ _) }
  refine ⟨{
    obj := T
    incl := i
    isStronglyCartesian :=
      have : toBase.IsHomLift (squareZeroPoint k k) i := IsHomLift.map toBase i
      inferInstance
    retraction := r
    retraction_isStronglyCartesian :=
      have : toBase.IsHomLift (squareZeroToPoint k k) r := IsHomLift.map toBase r
      inferInstance
    incl_retraction := ?_ }⟩
  have hb : i.base ≫ r.base = 𝟙 _ := eq_of_pointBase _ _
  refine Hom.ext' hb ((E.isPullback_pullbackFst _).hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact (congrArg (i.map.hom ≫ ·) (SchemeTorsor.MapOver.lift_hom_fst _ _ _ (whiskerLeft_fst _ _))).trans
      (SchemeTorsor.MapOver.lift_hom_fst _ _ _ (whiskerLeft_fst _ _))
  · refine ((i.map.comp r.map).isPullback.w.trans ?_).trans (Category.id_comp _).symm
    rw [← MonoidalCategory.whiskerLeft_comp, hb, MonoidalCategory.whiskerLeft_id,
      Category.comp_id]
    rfl

/-- The projection of the total space of the point of `E`. -/
def pointProjection (E : SchemeTorsor G X) : (ofTorsor E).torsor.tot ⟶ E.tot :=
  E.pullbackFst (fst X (pointBase k))

instance (E : SchemeTorsor G X) : IsIso (pointProjection E) :=
  (E.isPullback_pullbackFst _).isIso_fst_of_isIso

variable {E : SchemeTorsor G X}

/-- The retraction of a trivial deformation to the torsor. -/
def toTorsor (t : TrivialDeformation (M := k) toBase (ofTorsor E)) : t.obj.torsor.tot ⟶ E.tot :=
  t.retraction.map.hom ≫ pointProjection E

/-- The closed fibre of a trivial deformation. -/
def closedFibre (t : TrivialDeformation (M := k) toBase (ofTorsor E)) : E.tot ⟶ t.obj.torsor.tot :=
  CategoryTheory.inv (pointProjection E) ≫ t.incl.map.hom

/-- The retraction is the projection of a cartesian square over `X × S ⟶ X`. -/
theorem isPullback_toTorsor (t : TrivialDeformation (M := k) toBase (ofTorsor E)) :
    IsPullback (toTorsor t) t.obj.torsor.proj E.proj (fst X t.obj.base) :=
  (whiskerLeft_fst X t.retraction.base) ▸
    (t.retraction.map.comp (SchemeTorsor.MapOver.ofPullback E (fst X (pointBase k)))).isPullback

/-- The closed fibre of a trivial deformation is a section of the retraction. -/
theorem closedFibre_toTorsor (t : TrivialDeformation (M := k) toBase (ofTorsor E)) :
    closedFibre t ≫ toTorsor t = 𝟙 E.tot := by
  have h := congrArg (fun f : ofTorsor E ⟶ ofTorsor E ↦ f.map.hom) t.incl_retraction
  simp only [comp_hom, id_hom] at h
  simp [closedFibre, toTorsor, reassoc_of% h]

/-- The closed fibre of a trivial deformation lies over the closed point of the dual numbers. -/
theorem exists_closedFibre_toDualNumbers_eq
    (t : TrivialDeformation (M := k) toBase (ofTorsor E)) :
    ∃ f : E.tot ⟶ pointBase k,
      closedFibre t ≫ toDualNumbers t.toDeformation = f ≫ squareZeroPoint k k := by
  have := t.isHomLift
  have hb : t.incl.base ≫ eqToHom (IsHomLift.codomain_eq toBase (squareZeroPoint k k) t.incl) =
      squareZeroPoint k k :=
    ((IsHomLift.fac toBase (squareZeroPoint k k) t.incl).trans (Category.id_comp _)).symm
  refine ⟨CategoryTheory.inv (pointProjection E) ≫ (ofTorsor E).torsor.proj ≫
    snd X (ofTorsor E).base, ?_⟩
  rw [closedFibre, toDualNumbers, Category.assoc, ← Category.assoc t.incl.map.hom,
    t.incl.map.isPullback.w, Category.assoc, whiskerLeft_snd_assoc]
  exact (congrArg (fun g ↦ CategoryTheory.inv (pointProjection E) ≫
    (ofTorsor E).torsor.proj ≫ snd X (ofTorsor E).base ≫ g) hb).trans
      (by simp only [Category.assoc]; rfl)

end Point

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X}

/-- A trivial deformation of a torsor is a trivial thickening. -/
theorem isTrivialThickening (t : TrivialDeformation (M := k) toBase (ofTorsor E)) :
    IsTrivialThickening E (toTorsor t) (toDualNumbers t.toDeformation) (closedFibre t) where
  act_retraction :=
    (t.retraction.map.comp (SchemeTorsor.MapOver.ofPullback E (fst X (pointBase k)))).act_hom
  act_parameter := by simp only [toDualNumbers, reassoc_of% t.obj.torsor.act_proj]
  isIso_lift :=
    have := t.isHomLift
    have h : t.obj.base = squareZeroBase k k :=
      IsHomLift.codomain_eq toBase (squareZeroPoint k k) t.incl
    isIso_lift_of_isPullback (isPullback_toTorsor t) (eqToHom h)
  incl_retraction := closedFibre_toTorsor t
  epsilon_incl := by
    obtain ⟨f, hf⟩ := exists_closedFibre_toDualNumbers_eq t
    rw [globalMap_epsilonFunction, hf, epsilonFunction_comp_squareZeroPoint]

end Bun

namespace IsTrivialThickening

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {X Y : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X}
  {T : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {ρ : T.tot ⟶ E.tot} {τ : T.tot ⟶ squareZeroBase k k} {i : E.tot ⟶ T.tot}
  (h : IsTrivialThickening E ρ τ i)
include h

/-- A translation preserves the parameter. -/
theorem translate_parameter (γ : T.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :
    T.translate γ ≫ τ = τ := by
  simp [SchemeTorsor.translate, h.act_parameter]

variable [Algebra.FiniteType k H] [CompactSpace E.tot.left] [QuasiSeparatedSpace E.tot.left]

/-- A map fixing the closed fibre and the parameter fixes `1 + ε z`. -/
theorem comp_liePoint_eq {σ : T.tot ⟶ T.tot} (hσi : i ≫ σ = i) (hστ : σ ≫ τ = τ)
    (z : totalSections X.hom E.proj.left ⊤ ⊗[k] adjointComodule k H) :
    σ ≫ liePoint ρ τ z = liePoint ρ τ z := by
  have := h.isIso_lift
  rw [liePoint, comp_globalPointsEquiv]
  refine congrArg (globalPointsEquiv (H := H) T.tot)
    (WithConv.ofConv_injective (AlgHom.ext fun x ↦ ?_))
  simp only [AlgHom.comp_apply, liePointHom_apply, map_add, map_mul, AlgHom.commutes,
    globalMap_epsilonFunction, hστ]
  rw [← globalMap_totalFunctions, ← globalMap_comp]
  obtain ⟨⟨a, b⟩, hab⟩ := (bijective_dualNumberExpansion ρ τ).2
    (globalMap (σ ≫ ρ) (totalFunctions E (sectionForm z x)))
  have hiρ : ∀ c, globalMap i (globalMap ρ c) = c := fun c ↦ by
    rw [← globalMap_comp, h.incl_retraction, globalMap_id]
  have ha : a = totalFunctions E (sectionForm z x) := by
    have h' := congrArg (globalMap i) hab
    rwa [dualNumberExpansion, map_add, map_mul, h.epsilon_incl, zero_mul, add_zero, hiρ,
      ← globalMap_comp, reassoc_of% hσi, h.incl_retraction, globalMap_id] at h'
  rw [← hab, dualNumberExpansion, ha]
  linear_combination (globalMap ρ b) * epsilonFunction_mul_self τ

end IsTrivialThickening

namespace Bun

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))}
  {E : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) X}

/-- The map of a section is a translation by a point `1 + ε z`. -/
theorem translateBySection_eq (t : TrivialDeformation (M := k) toBase (ofTorsor E))
    (s : Γ(E.adjointBundle, ⊤)) :
    translateBySection t s = t.obj.torsor.translate
      (liePoint (toTorsor t) (toDualNumbers t.toDeformation) (E.sectionFunction s)) := by
  rw [← infinitesimalTranslation_eq_liePoint _ _ _ (dualNumberFunction_mul_self t.toDeformation)]
  rfl

variable [CompactSpace X.left] [QuasiSeparatedSpace X.left]

set_option backward.isDefEq.respectTransparency.types false in
/-- The infinitesimal automorphisms of a trivial deformation of a torsor `E` on a quasi-compact
quasi-separated scheme are the global sections of `ad E`, a section `s` acting by
`p ↦ p (1 + ε s(p))`. -/
theorem exists_equiv_infinitesimalAut (t : TrivialDeformation (M := k) toBase (ofTorsor E)) :
    ∃ e : Γ(E.adjointBundle, ⊤) ≃ t.toDeformation.infinitesimalAut,
      (∀ s, (e s).1.hom.map.hom = translateBySection t s) ∧
        ∀ s s', e (s + s') = e s * e s' := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  have : IsAffineHom G.hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  have := E.isAffineHom_proj
  have : CompactSpace E.tot.left := QuasiCompact.compactSpace_of_compactSpace E.proj.left
  have : QuasiSeparatedSpace E.tot.left := quasiSeparatedSpace_of_quasiSeparated E.proj.left
  have : IsAffineHom (fst E.tot G).left :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) E.tot.hom G.hom ‹_›
  have : CompactSpace (E.tot ⊗ G).left :=
    QuasiCompact.compactSpace_of_compactSpace (fst E.tot G).left
  have : QuasiSeparatedSpace (E.tot ⊗ G).left :=
    quasiSeparatedSpace_of_quasiSeparated (fst E.tot G).left
  have ht := isTrivialThickening t
  let T := t.obj.torsor
  let ρ := toTorsor t
  let τ := toDualNumbers t.toDeformation
  let γ := fun z ↦ liePoint (H := H) ρ τ z
  have hadd : ∀ z z', T.translate (γ z) ≫ T.translate (γ z') = T.translate (γ (z + z')) :=
    fun z z' ↦ by
      rw [T.translate_comp_translate, ht.comp_liePoint_eq ((T.comp_translate_eq_iff _ _).2 (ht.comp_liePoint z))
        (ht.translate_parameter _) z', ← liePoint_add]
  have hzero : T.translate (γ 0) = 𝟙 _ := by
    have h := liePoint_add ρ τ (0 : totalSections X.hom E.proj.left ⊤ ⊗[k] adjointComodule k H) 0
    rw [add_zero] at h
    simp only [γ, mul_eq_left.mp h.symm, T.translate_one]
  have hiso : ∀ z, IsIso (T.translate (γ z)) := fun z ↦
    ⟨T.translate (γ (-z)), by rw [hadd, add_neg_cancel, hzero],
      by rw [hadd, neg_add_cancel, hzero]⟩
  have := t.isHomLift
  have hbase : toBase.obj t.obj = squareZeroBase k k :=
    IsHomLift.codomain_eq toBase (squareZeroPoint k k) t.incl
  -- the automorphism of a section
  let σ : Γ(E.adjointBundle, ⊤) → (t.obj ⟶ t.obj) := fun s ↦
    { base := 𝟙 _
      map :=
        { hom := T.translate (γ (E.sectionFunction s))
          isPullback := by
            have := hiso (E.sectionFunction s)
            rw [MonoidalCategory.whiskerLeft_id]
            exact IsPullback.of_horiz_isIso ⟨by rw [T.translate_proj, Category.comp_id]⟩
          act_hom := (T.act_translate_iff _).2 ((ht.covariant_liePoint_iff _).2 s.2) } }
  have hσadd : ∀ s s', σ s ≫ σ s' = σ (s + s') := fun s s' ↦
    Hom.ext' (Category.comp_id _) (hadd _ _)
  have hσzero : σ 0 = 𝟙 _ := Hom.ext' rfl hzero
  let a : Γ(E.adjointBundle, ⊤) → Aut t.obj := fun s ↦
    ⟨σ s, σ (-s), by rw [hσadd, add_neg_cancel, hσzero], by rw [hσadd, neg_add_cancel, hσzero]⟩
  have hmem : ∀ s, a s ∈ t.toDeformation.infinitesimalAut := fun s ↦ by
    refine ⟨IsHomLift.of_fac' toBase (𝟙 _) (σ s) hbase hbase (by simp [σ]; rfl), ?_⟩
    refine Hom.ext' (Category.comp_id _) ?_
    have hi := (T.comp_translate_eq_iff (closedFibre t) _).2 (ht.comp_liePoint (E.sectionFunction s))
    rw [closedFibre, Category.assoc, cancel_epi] at hi
    exact hi
  let f : Γ(E.adjointBundle, ⊤) → t.toDeformation.infinitesimalAut := fun s ↦ ⟨a s, hmem s⟩
  have hf : Function.Bijective f := by
    refine ⟨fun s s' hss ↦ ?_, fun ⟨α, hα, hαi⟩ ↦ ?_⟩
    · have h₁ : T.translate (γ (E.sectionFunction s)) = T.translate (γ (E.sectionFunction s')) :=
        congrArg (fun u : t.toDeformation.infinitesimalAut ↦ u.1.hom.map.hom) hss
      have h₂ := (T.existsUnique_translate _ (T.translate_proj _)).unique h₁ rfl
      exact Subtype.ext ((ht.existsUnique_liePoint _ (ht.comp_liePoint _)).unique h₂ rfl)
    · have := hα
      have hb : α.hom.base = 𝟙 _ :=
        (IsHomLift.fac' toBase (𝟙 (squareZeroBase k k)) α.hom).trans (by simp; rfl)
      have hp : α.hom.map.hom ≫ T.proj = T.proj :=
        α.hom.map.isPullback.w.trans (by rw [hb, MonoidalCategory.whiskerLeft_id, Category.comp_id])
      obtain ⟨g, hg, -⟩ := T.existsUnique_translate _ hp
      have hi : closedFibre t ≫ T.translate g = closedFibre t := by
        rw [hg, closedFibre, Category.assoc]
        exact congrArg (_ ≫ ·) (congrArg (fun u : ofTorsor E ⟶ t.obj ↦ u.map.hom) hαi)
      obtain ⟨z, rfl, -⟩ := ht.existsUnique_liePoint g ((T.comp_translate_eq_iff _ _).1 hi)
      have hz := (ht.covariant_liePoint_iff z).1
        ((T.act_translate_iff _).1 (by rw [hg]; exact α.hom.map.act_hom))
      exact ⟨⟨z, hz⟩, Subtype.ext (Iso.ext (Hom.ext' hb.symm hg))⟩
  refine ⟨Equiv.ofBijective f hf, fun s ↦ (translateBySection_eq t s).symm,
    fun s s' ↦ Subtype.ext (Iso.ext ?_)⟩
  exact ((congrArg σ (add_comm s s')).trans (hσadd s' s).symm)

end Bun

end ClassicalLanglands
