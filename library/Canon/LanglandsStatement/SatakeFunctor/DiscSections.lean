import Canon.ClassicalLanglands.AdjointComodule
import Canon.ClassicalLanglands.AssociatedBundlePullback
import Canon.ClassicalLanglands.TorsorBundle
import Canon.ClassicalLanglands.TorsorMap
import Canon.LanglandsStatement.SatakeFunctor.DiscSections.HopfGroup
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing

/-!
# Adjoint sections on punctured discs

A torsor on the affine scheme of functions on a punctured disc has the module of sections of its
adjoint bundle.  It is a module over the functions and, by the structure map of the disc, over the
algebra of the test scheme; cartesian maps of torsors restrict these sections semilinearly.  The
discs are those in any proper scheme over a field and the group is any affine algebraic group; the
sources have a smooth curve and a reductive group.

## Main definitions

* `LanglandsStatement.DiscSections D P`: the adjoint sections of a torsor on a punctured disc.
* `LanglandsStatement.DiscSections.pullback`: their restriction.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  Opposite TensorProduct ClassicalLanglands

namespace LanglandsStatement

namespace PuncturedDiscData

section Base

variable {B : Scheme.{u}} {X S S' : Over B} {ι κ : Type u} [Fintype ι] [Fintype κ]

/-- The functions on the test scheme in a neighbourhood. -/
theorem discTestMap_π (x : ι → (S ⟶ X)) (n : ℕᵒᵖ) :
    discTestMap x ≫ limit.π ((graphsNeighbourhood x).op ⋙ Scheme.Γ) n =
      (neighbourhoodToTest x n.unop).appTop :=
  limit.lift_π _ n

/-- The map of neighbourhoods over the test schemes. -/
theorem neighbourhoodMap_toTest [IsSeparated X.hom] {a : S' ⟶ S} {x : ι → (S ⟶ X)}
    {x' : κ → (S' ⟶ X)} (h : IsSubtuple a x x') (n : ℕ) :
    h.neighbourhoodMap.app n ≫ neighbourhoodToTest x n = neighbourhoodToTest x' n ≫ a.left := by
  have e : testMap (X := X) a ≫ Limits.pullback.snd X.hom S.hom =
      Limits.pullback.snd X.hom S'.hom ≫ a.left :=
    Limits.pullback.lift_snd _ _ _
  refine (h.neighbourhoodMap_ι_assoc n _).trans ((congrArg (_ ≫ ·) e).trans ?_)
  exact (Category.assoc _ _ _).symm

/-- Restriction of discs respects the functions on the test schemes. -/
theorem discTestMap_discMap [IsSeparated X.hom] {a : S' ⟶ S} {x : ι → (S ⟶ X)}
    {x' : κ → (S' ⟶ X)} (h : IsSubtuple a x x') :
    discTestMap x ≫ h.discMap = a.left.appTop ≫ discTestMap x' := by
  refine limit.hom_ext fun n => ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (limMap_π _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (discTestMap_π x n)).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (discTestMap_π x' n)).symm
  refine (Scheme.Hom.comp_appTop (h.neighbourhoodMap.app n.unop)
    (neighbourhoodToTest x n.unop)).symm.trans ?_
  exact (congrArg Scheme.Hom.appTop (neighbourhoodMap_toTest h n.unop)).trans
    (Scheme.Hom.comp_appTop _ a.left)

end Base

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Restriction respects the algebras of the test schemes. -/
theorem functionsFunctor_baseHom {D D' : PuncturedDiscData X} (f : D ⟶ D') (r : D.algebra) :
    (functionsFunctor.map f).hom (D.baseHom r) = D'.baseHom (f.map.hom r) := by
  have h₁ : toPuncturedAt D.tuple D.puncturedLabels ≫ functionsMap f =
      (isSubtuple f).discMap ≫ toPuncturedAt D'.tuple D'.puncturedLabels :=
    ΓSpecIso_inv_appLE (isSubtuple f).discMap (puncturedAt_le f)
  have h₂ : discTestMap D.tuple ≫ (isSubtuple f).discMap =
      (testHom f.map).left.appTop ≫ discTestMap D'.tuple :=
    discTestMap_discMap (isSubtuple f)
  have h₃ : CommRingCat.ofHom f.map.hom.toRingHom ≫ (Scheme.ΓSpecIso _).inv =
      (Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv ≫ (testHom f.map).left.appTop :=
    Scheme.ΓSpecIso_inv_naturality _
  refine (congrArg (fun φ => φ.hom ((discTestMap D.tuple).hom
    ((Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv.hom r))) h₁).trans ?_
  refine congrArg (toPuncturedAt D'.tuple D'.puncturedLabels).hom ?_
  refine (congrArg (fun φ => φ.hom
    ((Scheme.ΓSpecIso (CommRingCat.of D.algebra)).inv.hom r)) h₂).trans ?_
  exact congrArg (discTestMap D'.tuple).hom (congrArg (fun φ => φ.hom r) h₃).symm

end PuncturedDiscData

section Total

variable {k : Type u} [Field k] {Y Y₁ Y₂ : Scheme.{u}} {T T₁ T₂ : Scheme.{u}}
  (f : Y ⟶ Spec (.of k)) (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k))
  (π : T ⟶ Y) (π₁ : T₁ ⟶ Y₁) (π₂ : T₂ ⟶ Y₂)
  (g : Y₁ ⟶ Y) (hg : g ≫ f = f₁) (q : T₁ ⟶ T) (hq : q ≫ π = π₁ ≫ g)
  (g' : Y₂ ⟶ Y₁) (hg' : g' ≫ f₁ = f₂) (q' : T₂ ⟶ T₁) (hq' : q' ≫ π₁ = π₂ ≫ g')

/-- The pullback of functions on total spaces along composites. -/
theorem totalPullback_totalPullback_top {g'' : Y₂ ⟶ Y} (hg'' : g'' ≫ f = f₂) {q'' : T₂ ⟶ T}
    (hq'' : q'' ≫ π = π₂ ≫ g'') (e : q' ≫ q = q'') (a : totalSections f π ⊤) :
    totalPullback f₁ f₂ π₁ π₂ g' hg' q' hq' ⊤ (totalPullback f f₁ π π₁ g hg q hq ⊤ a) =
      totalPullback f f₂ π π₂ g'' hg'' q'' hq'' ⊤ a :=
  (overMap_comp q _ q' _ _ _ a).trans (overMap_congr e _ _ _ _ a)

/-- The pullback of functions on the total space along its identity. -/
theorem totalPullback_id_top {g₀ : Y ⟶ Y} (hg₀ : g₀ ≫ f = f) {q₀ : T ⟶ T}
    (hq₀ : q₀ ≫ π = π ≫ g₀) (e : q₀ = 𝟙 T) (a : totalSections f π ⊤) :
    totalPullback f f π π g₀ hg₀ q₀ hq₀ ⊤ a = a :=
  (overMap_congr e _ (Category.id_comp _) _ le_rfl a).trans (overMap_id a)

end Total

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The sections of the adjoint bundle of a torsor on the functions on a punctured disc.  Here `X`
is any proper scheme over a field and the group any affine algebraic group; the sources have a
smooth curve and a reductive group.

See more: glc-ii-kac-moody-fle p.107 ; zhu-intro-affine-grassmannians p.19 ; zhu-intro-affine-grassmannians p.39
Convention: on the affine scheme of the functions, as the invariant functions on the torsor with values in the adjoint representation. -/
def DiscSections (D : PuncturedDiscData X)
    (P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))) :
    Type u :=
  ↥(equivariantSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left
    P.schemeAct P.schemeAct_proj (HopfAlgebra.adjointComodule k H) ⊤)

namespace DiscSections

variable {D D' D'' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
  {P'' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D''))}

instance : AddCommGroup (DiscSections D P) := by
  delta DiscSections
  infer_instance

/-- The sections over the global functions of the affine scheme. -/
instance moduleGlobal : Module Γ((testScheme (PuncturedDiscData.functionsFunctor.obj D)).left, ⊤)
    (DiscSections D P) := by
  delta DiscSections
  infer_instance

/-- The functions of the disc as global functions on its affine scheme. -/
abbrev globalHom (D : PuncturedDiscData X) : PuncturedDiscData.functionsFunctor.obj D →+*
    Γ((testScheme (PuncturedDiscData.functionsFunctor.obj D)).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (PuncturedDiscData.functionsFunctor.obj D))).inv.hom

instance moduleFunctions : Module (PuncturedDiscData.functionsFunctor.obj D) (DiscSections D P) :=
  Module.compHom _ (globalHom D)

/-- The underlying function on the torsor of a section. -/
def val (s : DiscSections D P) :
    totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left ⊤ ⊗[k]
      HopfAlgebra.adjointComodule k H :=
  Subtype.val s

@[ext]
theorem ext {s t : DiscSections D P} (h : s.val = t.val) : s = t :=
  Subtype.ext h

theorem val_smul (c : PuncturedDiscData.functionsFunctor.obj D) (s : DiscSections D P) :
    (c • s).val = (show totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
      P.proj.left ⊤ from (P.proj.left.app ⊤).hom (globalHom D c)) • s.val :=
  rfl

omit [Algebra.FiniteType k H] in
/-- The action maps of a map of torsors commute with it. -/
theorem schemeAct_comp {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P) :
    P'.schemeAct ≫ e.hom.left =
      productMap (H := H) (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
        (testScheme (PuncturedDiscData.functionsFunctor.obj D')).hom P.proj.left P'.proj.left
        (testHom (PuncturedDiscData.functionsFunctor.map f)).left (Over.w _) e.hom.left
        (congrArg CommaMorphism.left e.isPullback.w) ≫ P.schemeAct := by
  have h : P'.act.left ≫ e.hom.left =
      (lift (fst P'.tot (hopfGroup k H) ≫ e.hom) (snd P'.tot (hopfGroup k H))).left ≫
        P.act.left := by
    rw [← Over.comp_left, e.act_hom, Over.comp_left]
  simp only [SchemeTorsor.schemeAct]
  refine (Category.assoc _ _ _).trans ((congrArg _ h).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
  apply Limits.pullback.hom_ext <;> simp
  all_goals repeat' first
    | erw [Category.assoc]
    | erw [pullback.lift_fst]
    | erw [pullback.lift_snd]
    | erw [pullback.lift_fst_assoc]

/-- The restriction of sections along a cartesian map of torsors, semilinear over the restriction
of functions.

See more: glc-ii-kac-moody-fle p.107 ; zhu-intro-affine-grassmannians p.39 -/
def pullback (f : D ⟶ D')
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P) :
    DiscSections D P →ₛₗ[(PuncturedDiscData.functionsFunctor.map f).hom.toRingHom]
      DiscSections D' P' where
  toFun s := equivariantPullback (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
    (testScheme (PuncturedDiscData.functionsFunctor.obj D')).hom P.proj.left P'.proj.left
    P.schemeAct P.schemeAct_proj P'.schemeAct P'.schemeAct_proj
    (testHom (PuncturedDiscData.functionsFunctor.map f)).left (Over.w _) e.hom.left
    (congrArg CommaMorphism.left e.isPullback.w) (schemeAct_comp e)
    (HopfAlgebra.adjointComodule k H) ⊤ s
  map_add' := map_add _
  map_smul' c s := by
    refine Subtype.ext ((totalPullback_smul _ _ _ _ _ _ _ _ (HopfAlgebra.adjointComodule k H) ⊤
      _ s.1).trans (congrArg (· • _) ((totalPullback_app _ _ _ _ _ _ _ _ ⊤ _).trans ?_)))
    refine congrArg (P'.proj.left.app ⊤).hom ?_
    exact (congrArg (fun φ => φ.hom c) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      (PuncturedDiscData.functionsFunctor.map f).hom.toRingHom))).symm

/-- The pullback of functions on a torsor along a map of torsors. -/
def totalMap {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P) :
    totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom P.proj.left ⊤ →ₐ[k]
      totalSections (testScheme (PuncturedDiscData.functionsFunctor.obj D')).hom P'.proj.left ⊤ :=
  totalPullback (testScheme (PuncturedDiscData.functionsFunctor.obj D)).hom
    (testScheme (PuncturedDiscData.functionsFunctor.obj D')).hom P.proj.left P'.proj.left
    (testHom (PuncturedDiscData.functionsFunctor.map f)).left (Over.w _) e.hom.left
    (congrArg CommaMorphism.left e.isPullback.w) ⊤

/-- The underlying function of a restricted section. -/
theorem val_pullback {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    (s : DiscSections D P) :
    (pullback f e s).val = (totalMap e).toLinearMap.rTensor _ s.val :=
  rfl

omit [Algebra.FiniteType k H] in
/-- The pullback of functions on torsors is contravariantly functorial. -/
theorem totalMap_comp {f : D ⟶ D'} {g : D' ⟶ D''} {h : D ⟶ D''}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    (e' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map g)) P'' P')
    (e'' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map h)) P'' P)
    (he : e'.hom ≫ e.hom = e''.hom) : (totalMap e').comp (totalMap e) = totalMap e'' := by
  refine AlgHom.ext fun a => ?_
  exact totalPullback_totalPullback_top _ _ _ _ _ _ _ (Over.w _) _
    (congrArg CommaMorphism.left e.isPullback.w) _ (Over.w _) _
    (congrArg CommaMorphism.left e'.isPullback.w) (Over.w _)
    (congrArg CommaMorphism.left e''.isPullback.w) (congrArg CommaMorphism.left he) a

omit [Algebra.FiniteType k H] in
/-- The pullback of functions along the identity map of a torsor. -/
theorem totalMap_id {f : D ⟶ D}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P P)
    (he : e.hom = 𝟙 P.tot) : totalMap e = AlgHom.id k _ := by
  refine AlgHom.ext fun a => ?_
  exact totalPullback_id_top _ _ (Over.w _) (congrArg CommaMorphism.left e.isPullback.w) (congrArg CommaMorphism.left he) a

/-- The restriction of a restriction is the restriction along the composite. -/
theorem pullback_pullback {f : D ⟶ D'} {g : D' ⟶ D''} {h : D ⟶ D''}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P)
    (e' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map g)) P'' P')
    (e'' : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map h)) P'' P)
    (he : e'.hom ≫ e.hom = e''.hom) (s : DiscSections D P) :
    pullback g e' (pullback f e s) = pullback h e'' s := by
  refine ext ?_
  rw [val_pullback, val_pullback, val_pullback, ← totalMap_comp e e' e'' he,
    AlgHom.comp_toLinearMap, LinearMap.rTensor_comp]
  rfl

/-- The restriction along the identity changes nothing. -/
theorem pullback_id {f : D ⟶ D}
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P P)
    (he : e.hom = 𝟙 P.tot) (s : DiscSections D P) : pullback f e s = s := by
  refine ext ?_
  rw [val_pullback, totalMap_id e he, AlgHom.toLinearMap_id, LinearMap.rTensor_id]
  rfl

instance moduleAlgebra : Module D.algebra (DiscSections D P) :=
  Module.compHom _ D.baseHom

theorem smul_eq (r : D.algebra) (s : DiscSections D P) : r • s = D.baseHom r • s :=
  rfl

/-- The functions on a punctured disc as an algebra over that of the test scheme. -/
instance baseAlgebra (D : PuncturedDiscData X) :
    Algebra D.algebra (PuncturedDiscData.functionsFunctor.obj D) :=
  D.baseHom.toAlgebra

instance instIsScalarTower : IsScalarTower D.algebra (PuncturedDiscData.functionsFunctor.obj D) (DiscSections D P) :=
  ⟨fun r c s => (congrArg (· • s) (Algebra.smul_def r c)).trans (mul_smul _ c s)⟩

/-- The restriction of sections, semilinear over the map of algebras. -/
def pullbackₛₗ (f : D ⟶ D')
    (e : SchemeTorsor.MapOver (testHom (PuncturedDiscData.functionsFunctor.map f)) P' P) :
    DiscSections D P →ₛₗ[f.map.hom.toRingHom] DiscSections D' P' where
  toFun := pullback f e
  map_add' := map_add _
  map_smul' r s := by
    rw [smul_eq, map_smulₛₗ, smul_eq]
    exact congrArg (· • _) (PuncturedDiscData.functionsFunctor_baseHom f r)

end DiscSections

end LanglandsStatement
