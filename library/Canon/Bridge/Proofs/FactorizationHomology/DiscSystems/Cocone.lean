/-
Cocones on systems of families of discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Pullback

/-!
# Cocones on systems of discs

Values with operations satisfying the laws, colimit preserving and linear in each variable. They
pull back along maps of systems and push forward along colimit preserving linear functors; on the
embedded discs of an oriented surface they are the cocones `Canon.DiscCocone`.

## Main definitions

* `DiscSystem.Cocone`: the cocones, a category with their isomorphisms as morphisms.
* `DiscSystem.Cocone.comap`, `DiscSystem.comapFunctor`: pullback along a map of systems.
* `DiscSystem.Cocone.postcomp`: followed by a functor.
* `DiscSystem.discEquivalence`: cocones on embedded discs are those of `Canon.DiscCocone`.
-/

open CategoryTheory Limits MonoidalCategory Canon DiscConfiguration

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem

universe w uY uZ uA vA uE vE uF vF uM

variable {S : DiscSystem.{uY}} {T : DiscSystem.{uZ}} {A : Type uA} [Category.{vA} A]
  {E : Type uE} [Category.{vE} E] {E' : Type uF} [Category.{vF} E'] [MonoidalCategory A]

omit [MonoidalCategory A] in
theorem app_app_eqToHom {C : Type*} [Category C] {r : ℕ} {F G : C ⥤ (Fin r → A) ⥤ E}
    (η : F ⟶ G) {a b : C} (h : a = b) (X : Fin r → A)
    (h₁ : (G.obj a).obj X = (G.obj b).obj X) :
    (η.app a).app X ≫ eqToHom h₁ =
      eqToHom (by rw [h]) ≫ (η.app b).app X := by
  subst h
  simp

/-- Values followed by a functor. -/
abbrev Value.postcomp (Φ : E ⥤ E') (V : Value S A E) : Value S A E' :=
  fun r => V r ⋙ (Functor.whiskeringRight _ _ _).obj Φ

namespace Ops

variable {V : Value T A E}

/-- Operations followed by a functor. -/
def postcomp (Φ : E ⥤ E') (O : Ops V) : Ops (V.postcomp Φ) where
  relabel τ := Functor.isoWhiskerRight (O.relabel τ) ((Functor.whiskeringRight _ _ _).obj Φ)
  fuse r := Functor.isoWhiskerRight (O.fuse r) ((Functor.whiskeringRight _ _ _).obj Φ)
  unit r := Functor.isoWhiskerRight (O.unit r) ((Functor.whiskeringRight _ _ _).obj Φ)

/-- The given operations compare with those followed by a functor. -/
def postcompComparison (Φ : E ⥤ E') (O : Ops V) :
    Comparison O (O.postcomp Φ) (Map.id T) Φ where
  app r := NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} p => by
    obtain ⟨p⟩ := p
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg (fun q => ((Functor.whiskeringRight _ _ _).obj Φ).map ((V r).map q))
      (congrArg (Quot.mk _) (Path.ext rfl : p = p.map continuous_id))
  relabel_comm τ e X :=
    (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
  fuse_comm e X :=
    (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm
  unit_comm e X :=
    (Category.comp_id _).trans ((Category.id_comp _).trans (Category.id_comp _)).symm

variable [BraidedCategory A] [BalancedBraided A] {O : Ops V}

theorem Laws.pullback (φ : Map S T) (h : O.Laws) : (O.pullback φ).Laws :=
  ((Ops.pullbackComparison φ O).lawsOn_preimage h).mono fun _ _ _ => trivial

theorem Laws.postcomp (Φ : E ⥤ E') (h : O.Laws) : (O.postcomp Φ).Laws :=
  ((O.postcompComparison Φ).lawsOn_image h).mono fun _ e _ => ⟨e, trivial, rfl⟩

end Ops

section Cocones

variable (k : Type w) [CommRing k] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  [Linear k A] [Preadditive E] [Linear k E]

variable (A E S) in
/-- Values on a system, colimit preserving and linear in each variable, with operations which
satisfy the laws. -/
structure Cocone where
  /-- The values. -/
  value : Value S A E
  /-- The operations. -/
  ops : Ops value
  preservesColimits : ∀ {r : ℕ} (e : S.Y r) (X : Fin r → A) (i : Fin r),
    PreservesColimitsOfSize.{vA, vA} (DiscTuple.update X i ⋙ (value r).obj ⟨e⟩)
  additive : ∀ {r : ℕ} (e : S.Y r) (X : Fin r → A) (i : Fin r),
    (DiscTuple.update X i ⋙ (value r).obj ⟨e⟩).Additive
  linear : ∀ {r : ℕ} (e : S.Y r) (X : Fin r → A) (i : Fin r),
    haveI := additive e X i
    (DiscTuple.update X i ⋙ (value r).obj ⟨e⟩).Linear k
  laws : ops.Laws

variable {k}

namespace Cocone

/-- A morphism of cocones with the same values: isomorphisms of the values which commute with the
operations. -/
@[ext]
structure Hom (σ σ' : Cocone S A E k) where
  /-- The isomorphisms of the values. -/
  iso : ∀ r, σ.value r ≅ σ'.value r
  relabel_comm : ∀ {r : ℕ} (τ : Equiv.Perm (Fin r)), (σ.ops.relabel τ).hom ≫ (iso r).hom =
    Functor.whiskerLeft (S.preFunctor (DiscConfiguration.relabel τ))
      (Functor.whiskerRight (iso r).hom
        ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ))) ≫ (σ'.ops.relabel τ).hom
  fuse_comm : ∀ r, (σ.ops.fuse r).hom ≫ Functor.whiskerRight (iso (r + 1)).hom
      ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r)) =
    Functor.whiskerLeft (S.preFunctor (DiscConfiguration.pair r))
      (iso (r + 2)).hom ≫ (σ'.ops.fuse r).hom
  unit_comm : ∀ r, (σ.ops.unit r).hom ≫ Functor.whiskerRight (iso (r + 1)).hom
      ((Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r)) =
    Functor.whiskerLeft (S.preFunctor (DiscConfiguration.drop r))
      (iso r).hom ≫ (σ'.ops.unit r).hom

instance : Category (Cocone S A E k) where
  Hom := Hom
  id σ :=
    { iso := fun _ => Iso.refl _
      relabel_comm := fun τ => by simp
      fuse_comm := fun r => by simp
      unit_comm := fun r => by simp }
  comp f g :=
    { iso := fun r => f.iso r ≪≫ g.iso r
      relabel_comm := fun τ => by
        simp only [Iso.trans_hom, Functor.whiskerRight_comp, Functor.whiskerLeft_comp,
          Category.assoc]
        rw [← g.relabel_comm τ, ← Category.assoc, f.relabel_comm τ, Category.assoc]
      fuse_comm := fun r => by
        simp only [Iso.trans_hom, Functor.whiskerRight_comp, Functor.whiskerLeft_comp,
          Category.assoc]
        rw [← g.fuse_comm r, ← Category.assoc, f.fuse_comm r, Category.assoc]
      unit_comm := fun r => by
        simp only [Iso.trans_hom, Functor.whiskerRight_comp, Functor.whiskerLeft_comp,
          Category.assoc]
        rw [← g.unit_comm r, ← Category.assoc, f.unit_comm r, Category.assoc] }
  id_comp f := Hom.ext (funext fun r => Iso.refl_trans _)
  comp_id f := Hom.ext (funext fun r => Iso.trans_refl _)
  assoc f g h := Hom.ext (funext fun r => Iso.trans_assoc _ _ _)

/-- A cocone pulled back along a map of systems. -/
def comap (φ : Map S T) (σ : Cocone T A E k) : Cocone S A E k where
  value := σ.value.pullback φ
  ops := σ.ops.pullback φ
  preservesColimits e := σ.preservesColimits (φ.toMap _ e)
  additive e := σ.additive (φ.toMap _ e)
  linear e := σ.linear (φ.toMap _ e)
  laws := σ.laws.pullback φ

variable [Preadditive E'] [Linear k E'] (Φ : E ⥤ E') [Φ.Additive] [Φ.Linear k]
  [PreservesColimitsOfSize.{vA, vA} Φ]

/-- A cocone followed by a colimit preserving linear functor. -/
def postcomp (σ : Cocone S A E k) : Cocone S A E' k where
  value := σ.value.postcomp Φ
  ops := σ.ops.postcomp Φ
  preservesColimits e X i :=
    haveI := σ.preservesColimits e X i
    comp_preservesColimits (DiscTuple.update X i ⋙ (σ.value _).obj ⟨e⟩) Φ
  additive e X i :=
    haveI := σ.additive e X i
    inferInstanceAs ((DiscTuple.update X i ⋙ (σ.value _).obj ⟨e⟩) ⋙ Φ).Additive
  linear e X i :=
    haveI := σ.additive e X i
    haveI := σ.linear e X i
    inferInstanceAs (((DiscTuple.update X i ⋙ (σ.value _).obj ⟨e⟩) ⋙ Φ).Linear k)
  laws := σ.laws.postcomp Φ

end Cocone

/-- Pullback of cocones along a map of systems. -/
def comapFunctor (φ : Map S T) : Cocone T A E k ⥤ Cocone S A E k where
  obj := Cocone.comap φ
  map {σ σ'} f :=
    { iso := fun r => Functor.isoWhiskerLeft _ (f.iso r)
      relabel_comm := fun {r} τ => by
        ext x X
        have h := congr_app (congr_app (f.relabel_comm τ)
          ((FundamentalGroupoid.map (φ.toMap r)).obj x)) X
        simp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, NatTrans.comp_app,
          Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.whiskeringLeft_obj_map,
          Cocone.comap, Ops.pullback, Map.preIso, Iso.trans_hom, Functor.isoWhiskerRight_hom, eqToIso.hom,
          Functor.isoWhiskerLeft_hom, Category.assoc, eqToHom_app, Functor.comp_map,
          eqToHom_map] at h ⊢
        rw [h]
        exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (app_app_eqToHom _
          (Functor.congr_obj (φ.preFunctor_comp _) x) _ _))).trans (Category.assoc _ _ _)).symm
      fuse_comm := fun r => by
        ext x X
        have h := congr_app (congr_app (f.fuse_comm r)
          ((FundamentalGroupoid.map (φ.toMap (r + 1))).obj x)) X
        simp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, NatTrans.comp_app,
          Functor.whiskerRight_app, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
          Cocone.comap, Ops.pullback, Map.preIso, Iso.trans_hom, Functor.isoWhiskerRight_hom, eqToIso.hom,
          Functor.isoWhiskerLeft_hom, Category.assoc, eqToHom_app, eqToHom_map,
          Functor.whiskerLeft_twice, Functor.associator_inv_app, Functor.associator_hom_app,
          Category.id_comp] at h ⊢
        rw [h]
        exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (app_app_eqToHom _
          (Functor.congr_obj (φ.preFunctor_comp _) x) _ _))).trans (Category.assoc _ _ _)).symm
      unit_comm := fun r => by
        ext x X
        have h := congr_app (congr_app (f.unit_comm r)
          ((FundamentalGroupoid.map (φ.toMap (r + 1))).obj x)) X
        simp only [Functor.comp_obj, Functor.whiskeringLeft_obj_obj, NatTrans.comp_app,
          Functor.whiskerRight_app, Functor.whiskeringLeft_obj_map, Functor.whiskerLeft_app,
          Cocone.comap, Ops.pullback, Map.preIso, Iso.trans_hom, Functor.isoWhiskerRight_hom, eqToIso.hom,
          Functor.isoWhiskerLeft_hom, Category.assoc, eqToHom_app, eqToHom_map,
          Functor.whiskerLeft_twice, Functor.associator_inv_app, Functor.associator_hom_app,
          Category.id_comp] at h ⊢
        rw [h]
        exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (app_app_eqToHom _
          (Functor.congr_obj (φ.preFunctor_comp _) x) _ _))).trans (Category.assoc _ _ _)).symm }
  map_id _ := Cocone.Hom.ext (funext fun _ => Functor.isoWhiskerLeft_refl _ _)
  map_comp _ _ := Cocone.Hom.ext (funext fun _ => Functor.isoWhiskerLeft_trans _ _ _)

section Disc

variable {M : Type uM} [TopologicalSpace M] (o : SurfaceOrientation M)

/-- Cocones on the embedded discs of an oriented surface are the cocones of the surface. -/
def discEquivalence : Cocone (disc o) A E k ≌ DiscCocone k A E o where
  functor :=
    { obj := fun σ =>
        { value := σ.value
          relabel := σ.ops.relabel
          fuse := σ.ops.fuse
          unit := σ.ops.unit
          preservesColimits := σ.preservesColimits
          additive := σ.additive
          linear := σ.linear
          relabel_one := fun e => σ.laws.relabel_one e trivial
          relabel_mul := fun τ τ' e => σ.laws.relabel_mul τ τ' e trivial
          fuse_relabel := fun τ e => σ.laws.fuse_relabel τ e trivial
          unit_relabel := fun τ e => σ.laws.unit_relabel τ e trivial
          fuse_fuse := fun e => σ.laws.fuse_fuse e trivial
          unit_unit := fun e => σ.laws.unit_unit e trivial
          fuse_unit := fun e => σ.laws.fuse_unit e trivial
          fuse_assoc := fun e => σ.laws.fuse_assoc e trivial
          fuse_unit_left := fun e => σ.laws.fuse_unit_left e trivial
          fuse_unit_right := fun e => σ.laws.fuse_unit_right e trivial
          fuse_braiding := fun e => σ.laws.fuse_braiding e trivial
          turn_twist := fun e => σ.laws.turn_twist e trivial }
      map := fun f => ⟨f.iso, f.relabel_comm, f.fuse_comm, f.unit_comm⟩ }
  inverse :=
    { obj := fun σ =>
        { value := σ.value
          ops := ⟨σ.relabel, σ.fuse, σ.unit⟩
          preservesColimits := σ.preservesColimits
          additive := σ.additive
          linear := σ.linear
          laws :=
            { relabel_one := fun e _ => σ.relabel_one e
              relabel_mul := fun τ τ' e _ => σ.relabel_mul τ τ' e
              fuse_relabel := fun τ e _ => σ.fuse_relabel τ e
              unit_relabel := fun τ e _ => σ.unit_relabel τ e
              fuse_fuse := fun e _ => σ.fuse_fuse e
              unit_unit := fun e _ => σ.unit_unit e
              fuse_unit := fun e _ => σ.fuse_unit e
              fuse_assoc := fun e _ => σ.fuse_assoc e
              fuse_unit_left := fun e _ => σ.fuse_unit_left e
              fuse_unit_right := fun e _ => σ.fuse_unit_right e
              fuse_braiding := fun e _ => σ.fuse_braiding e
              turn_twist := fun e _ => σ.turn_twist e } }
      map := fun f => ⟨f.iso, f.relabel_comm, f.fuse_comm, f.unit_comm⟩ }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end Disc

end Cocones

end FactorizationHomology.Bridge.DiscSystem

end
