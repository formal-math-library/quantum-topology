/-
Cocones read on tame planes, compared along maps of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.ReadingFull
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskShrink
import Canon.Bridge.Proofs.FactorizationHomology.Pattern.UnionStraightening
import Canon.Bridge.Proofs.FactorizationHomology.Smooth.PostMap

/-!
# Readings on tame planes along maps of surfaces

The cocone read on the tame planes of a surface, pulled back along a map of surfaces, is the one
read from the composite cocone.  So a morphism of given cocones over a map of surfaces is that of
exactly one isomorphism of the cocones on disks.

## Main definitions

* `FactorizationHomology.Bridge.precompReadingHom`: the pulled back reading.

## Main results

* `FactorizationHomology.Bridge.existsUnique_iso_over`: the isomorphism of cocones on disks.
-/

open CategoryTheory Limits MonoidalCategory Canon
open FactorizationHomology.Bridge.DiskFunctor
open PrTensor

noncomputable section

namespace FactorizationHomology.Bridge

universe w u

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w+1} k} [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] [BalancedBraided A.carrier]
  {F : DiskFunctor.{w, w + 1} (C := Surface.{u} false) (Surface.continuous_comp false)
    (Surface.IsDiskUnion false)}
  {L : F.LinearStructure k} {Q : PlaneProducts F unionModel.{u} A.carrier}
  (hQ : Q.IsUniversal L) (hl : Q.Laws)
  {E E' : PresentableLinearCategory.{w, w, w + 1} k} {U M : Surface.{u} false} (a : U ⟶ M)

variable (G : F.PathCocone M E'.carrier)

/-- Cocones followed by isomorphic functors are isomorphic. -/
def DiskFunctor.PathCocone.postcompCongr {C : Type*} [Category C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C} {P : C → Prop}
    {F : DiskFunctor.{w, w + 1} hC P} {N : C} {B : Type*} [Category B] {B' : Type*} [Category B']
    (G : F.PathCocone N B) {Φ Φ' : B ⥤ B'} (φ : Φ ≅ Φ') : G.postcomp Φ ≅ G.postcomp Φ' :=
  PathCocone.isoMk (G' := G.postcomp Φ') (fun X f => Functor.isoWhiskerLeft (G.cocone.leg X f) φ)
    (fun _ _ _ _ => by ext x; simp [PathCocone.postcomp, PathCocone.postcompCocone])
    (fun X f g γ => by
      ext x
      exact φ.hom.naturality _)

/-- The component of an equality of functors. -/
theorem eq_eqToHom_app {B B' : Type*} [Category B] [Category B'] {Φ Φ' : B ⥤ B'} (h : Φ = Φ')
    (x : B) : (eqToIso h).hom.app x = eqToHom (congrArg (·.obj x) h) :=
  eqToHom_app h x

/-- Two isomorphisms over maps in turn, as a rearrangement. -/
theorem over_rearrange {B₀ B₁ B₂ : Type*} [Category B₀] [Category B₁] [Category B₂]
    (Φ : B₀ ⥤ B₁) (Ψ : B₁ ⥤ B₂) {Ω : B₀ ⥤ B₂} (φ : Ω ≅ Φ ⋙ Ψ) {x x' : B₀} (e₀ : x ⟶ x')
    {g g' t : B₁} {μ : Φ.obj x ⟶ g} {q₀ : g ⟶ g'} {e : g' ⟶ t} {θ : Φ.obj x' ⟶ t}
    {n₁ n₂ n₃ t₂ t₃ : B₂} {μ' : Ψ.obj g ⟶ n₁} {q₁ : n₁ ⟶ n₂} {q₂ : n₂ ⟶ n₃} {e₂ : n₃ ⟶ t₃}
    {θ' : Ψ.obj t ⟶ t₂} (cs : t₂ ⟶ t₃) {q : n₁ ⟶ n₃} {p₀ : g ⟶ g'} (hm : μ ≫ q₀ ≫ e = Φ.map e₀ ≫ θ)
    (key : μ' ≫ q ≫ e₂ = Ψ.map (p₀ ≫ e) ≫ θ' ≫ cs) (h₀ : q₀ = p₀) (h₁ : q₁ ≫ q₂ = q) :
    (φ.hom.app x ≫ 𝟙 _ ≫ Ψ.map μ ≫ 𝟙 _ ≫ μ' ≫ q₁) ≫ q₂ ≫ e₂ =
      Ω.map e₀ ≫ φ.hom.app x' ≫ Ψ.map θ ≫ θ' ≫ cs := by
  subst h₀ h₁
  rw [φ.hom.naturality_assoc]
  simp only [Category.id_comp, Category.assoc, Functor.comp_map, ← Functor.map_comp_assoc]
  rw [← hm]
  simp only [Category.assoc] at key
  rw [key]
  simp

/-- A comparison of a cocone between equal maps, as a rearrangement. -/
theorem cell_eqToIso {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    {hC : ContinuousComp C} {P : C → Prop} {F : DiskFunctor.{w, w + 1} hC P} {N : C}
    {B : Type*} [Category B] (G : F.SliceCocone N B) {X Y : {X : C // P X}} (b : X.1 ⟶ Y.1)
    {f₁ f₂ f₃ : X.1 ⟶ N} {g g' : Y.1 ⟶ N} (w₁ : b ≫ g = f₁) (w₃ : b ≫ g' = f₃) (hg : g = g')
    (h : f₁ = f₂) (h' : f₂ = f₃) (x : F.obj X) {z : B}
    (m : (G.leg Y g').obj (((F.map X Y).obj ⟨b⟩).obj x) ⟶ z) :
    (G.cell b g f₁ w₁).hom.app x ≫
        (eqToIso (congrArg (G.leg Y) hg)).hom.app (((F.map X Y).obj ⟨b⟩).obj x) ≫ m =
      (eqToIso (congrArg (G.leg X) h)).hom.app x ≫
        eqToHom (congrArg (fun f => (G.leg X f).obj x) h') ≫
          (G.cell b g' f₃ w₃).hom.app x ≫ m := by
  subst hg h h'
  simp

/-- Tame planes after two maps of surfaces. -/
theorem postcomp_postcomp {V W : Surface.{u} false} (a : U ⟶ V) (b : V ⟶ W) (c : U ⟶ W)
    (hc : a ≫ b = c) {r : ℕ} (y : TamePlanes U r) :
    (y.postcomp a).postcomp b = y.postcomp c := by
  subst hc
  exact TamePlanes.ext (Subtype.ext (funext fun _ => Category.assoc _ _ _))

/-- The legs at tame planes after a map of surfaces. -/
def precompLegsIso (r : ℕ) :
    (smoothUnionModel U).legs (G.precomp a) r ≅
      FundamentalGroupoid.map ((DiscSystem.smoothPostMap a).toMap r) ⋙
        (smoothUnionModel M).legs G r :=
  NatIso.ofComponents
    (fun y => eqToIso (congrArg (G.cocone.leg (unionModel.obj r))
      (smoothUnionModel_map_postcomp a y.as).symm)) <| by
    rintro y y' ⟨p⟩
    exact PathCocone.move_eqToHom G _ _ _ (smoothUnionModel_map_postcomp a y.as).symm
      (smoothUnionModel_map_postcomp a y'.as).symm fun t =>
        (smoothUnionModel_map_postcomp a (p t)).symm

variable {G} (hG : ∀ X f, L.IsLinearLeg (G.cocone.leg X f))

/-- The reading of a composite cocone is the reading pulled back. -/
def precompReadingHom :
    PlaneProducts.cocone (smoothUnionModel U) hQ hl (G.precomp a) (fun X _ => hG X _) ⟶
      (PlaneProducts.cocone (smoothUnionModel M) hQ hl G hG).comap
        (DiscSystem.smoothPostMap a) where
  iso r := Functor.isoWhiskerRight (precompLegsIso a G r)
    ((Functor.whiskeringLeft _ _ _).obj (Q.mult r))
  relabel_comm {r} τ := by
    ext y X
    simp [PlaneProducts.cocone, DiscSystem.Cocone.comap, PlaneProducts.ops,
      DiscSystem.Ops.pullback, DiscSystem.Map.preIso, precompLegsIso, RoundModel.cellIso,
      eqToHom_app, eqToHom_map]
    exact cell_eqToIso G.cocone _ _ _ (smoothUnionModel_map_postcomp a _).symm
      (smoothUnionModel_map_postcomp a _).symm
      (congrArg ((smoothUnionModel M).map _)
        ((DiscSystem.smoothPostMap a).toMap_pre (DiscConfiguration.relabel τ) _)) _ _
  fuse_comm r := by
    ext y X
    simp [PlaneProducts.cocone, DiscSystem.Cocone.comap, PlaneProducts.ops,
      DiscSystem.Ops.pullback, DiscSystem.Map.preIso, precompLegsIso, RoundModel.cellIso,
      eqToHom_app, eqToHom_map]
    exact cell_eqToIso G.cocone _ _ _ (smoothUnionModel_map_postcomp a _).symm
      (smoothUnionModel_map_postcomp a _).symm
      (congrArg ((smoothUnionModel M).map _)
        ((DiscSystem.smoothPostMap a).toMap_pre (DiscConfiguration.pair r) _)) _ _
  unit_comm r := by
    ext y X
    simp [PlaneProducts.cocone, DiscSystem.Cocone.comap, PlaneProducts.ops,
      DiscSystem.Ops.pullback, DiscSystem.Map.preIso, precompLegsIso, RoundModel.cellIso,
      eqToHom_app, eqToHom_map]
    exact cell_eqToIso G.cocone _ _ _ (smoothUnionModel_map_postcomp a _).symm
      (smoothUnionModel_map_postcomp a _).symm
      (congrArg ((smoothUnionModel M).map _)
        ((DiscSystem.smoothPostMap a).toMap_pre (DiscConfiguration.drop r) _)) _ _

section Over

variable {hQ hl} {G₀ : F.PathCocone U E.carrier}
  {hG₀ : ∀ X f, L.IsLinearLeg (G₀.cocone.leg X f)}
  {σ₀ : DiscSystem.Cocone (DiscSystem.smooth U) A.carrier E.carrier k}
  {σ : DiscSystem.Cocone (DiscSystem.smooth M) A.carrier E'.carrier k}
  (e₀ : PlaneProducts.cocone (smoothUnionModel U) hQ hl G₀ hG₀ ≅ σ₀)
  (e : PlaneProducts.cocone (smoothUnionModel M) hQ hl G hG ≅ σ) (Φ : E ⟶ E')

/-- An isomorphism of cocones on disks over a map of surfaces reads as the given isomorphisms of
values. -/
def IsOver (θ : ∀ (r : ℕ) (y : TamePlanes U r) (X : Fin r → A.carrier),
      Φ.functor.obj (σ₀.value.obj y X) ⟶ σ.value.obj (y.postcomp a) X)
    (m : G₀.postcomp Φ.functor ≅ G.precomp a) : Prop :=
  ∀ (r : ℕ) (y : TamePlanes U r) (X : Fin r → A.carrier),
    (m.hom.hom.app (unionModel.obj r) ((smoothUnionModel U).map r y)).app ((Q.mult r).obj X) ≫
        (((precompReadingHom hQ hl a hG).iso r).hom.app ⟨y⟩).app X ≫
          ((e.hom.iso r).hom.app ⟨y.postcomp a⟩).app X =
      Φ.functor.map (((e₀.hom.iso r).hom.app ⟨y⟩).app X) ≫ θ r y X

/-- **A morphism of cocones over a map of surfaces is that of exactly one isomorphism of the
cocones on disks.** -/
theorem existsUnique_iso_over
    (θ : haveI := Φ.linear
      haveI := Φ.preservesColimits
      σ₀.postcomp Φ.functor ⟶ σ.comap (DiscSystem.smoothPostMap a)) :
    ∃! m : G₀.postcomp Φ.functor ≅ G.precomp a,
      IsOver a hG e₀ e Φ (fun r y X => ((θ.iso r).hom.app ⟨y⟩).app X) m := by
  have := Φ.linear
  have := Φ.preservesColimits
  let P := DiscSystem.Cocone.toIso (precompReadingHom hQ hl a hG) ≪≫
    (DiscSystem.comapFunctor (DiscSystem.smoothPostMap a)).mapIso e
  let f := (PlaneProducts.coconePostcompIso (smoothUnionModel U) hQ hl G₀ Φ hG₀).hom ≫
    DiscSystem.Cocone.postcompHom Φ.functor e₀.hom ≫ θ ≫ P.inv
  obtain ⟨m, hm, hu⟩ := (PlaneProducts.bijective_coconeHom (hQ := hQ) (hl := hl)
    straightening_smooth (diskShrinkSystem F U) unionModel_covers).existsUnique f
  have hP : f ≫ P.hom =
      (PlaneProducts.coconePostcompIso (smoothUnionModel U) hQ hl G₀ Φ hG₀).hom ≫
        DiscSystem.Cocone.postcompHom Φ.functor e₀.hom ≫ θ := by
    refine (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans (congrArg _ ?_)))
    exact (Category.assoc _ _ _).trans ((congrArg (θ ≫ ·) P.inv_hom_id).trans (Category.comp_id θ))
  refine ⟨m, fun r y X => ?_, fun m' hm' => hu m' ?_⟩
  · exact (congrArg (fun u => ((u.iso r).hom.app ⟨y⟩).app X)
      ((congrArg (· ≫ P.hom) hm).trans hP)).trans (Category.id_comp _)
  · refine (cancel_mono P.hom).1 (DiscSystem.Cocone.Hom.ext (funext fun r => Iso.ext ?_))
    rw [hP]
    ext ⟨y⟩ X
    exact (hm' r y X).trans (Category.id_comp _).symm

end Over

section Comp

variable {hQ hl} {E'' : PresentableLinearCategory.{w, w, w + 1} k} {N : Surface.{u} false}
  (b : M ⟶ N) (c : U ⟶ N) (hc : a ≫ b = c)
  {G₀ : F.PathCocone U E.carrier} {hG₀ : ∀ X f, L.IsLinearLeg (G₀.cocone.leg X f)}
  {G₂ : F.PathCocone N E''.carrier} (hG₂ : ∀ X f, L.IsLinearLeg (G₂.cocone.leg X f))
  {σ₀ : DiscSystem.Cocone (DiscSystem.smooth U) A.carrier E.carrier k}
  {σ : DiscSystem.Cocone (DiscSystem.smooth M) A.carrier E'.carrier k}
  {σ₂ : DiscSystem.Cocone (DiscSystem.smooth N) A.carrier E''.carrier k}
  {e₀ : PlaneProducts.cocone (smoothUnionModel U) hQ hl G₀ hG₀ ≅ σ₀}
  {e : PlaneProducts.cocone (smoothUnionModel M) hQ hl G hG ≅ σ}
  {e₂ : PlaneProducts.cocone (smoothUnionModel N) hQ hl G₂ hG₂ ≅ σ₂}
  {Φ : E ⟶ E'} {Ψ : E' ⟶ E''} {Ω : E ⟶ E''} (φ : Ω.functor ≅ Φ.functor ⋙ Ψ.functor)

omit [BraidedCategory A.carrier] [BalancedBraided A.carrier] in
/-- Two isomorphisms over maps of surfaces give one over the composite. -/
def overComp (m : G₀.postcomp Φ.functor ≅ G.precomp a)
    (m' : G.postcomp Ψ.functor ≅ G₂.precomp b) : G₀.postcomp Ω.functor ≅ G₂.precomp c :=
  PathCocone.postcompCongr G₀ φ ≪≫
    (PathCocone.postcompComp G₀ Φ.functor Ψ.functor).symm ≪≫
      PathCocone.postcompMapIso m Ψ.functor ≪≫
        (PathCocone.postcompPrecomp G a Ψ.functor).symm ≪≫
          PathCocone.precompMapIso m' a ≪≫ (PathCocone.precompComp G₂ a b c hc).symm

/-- An isomorphism over a map of surfaces at a map of planes equal to a family. -/
theorem IsOver.move {G₁ : F.PathCocone N E''.carrier}
    {hG₁ : ∀ X f, L.IsLinearLeg (G₁.cocone.leg X f)}
    {e₁ : PlaneProducts.cocone (smoothUnionModel N) hQ hl G₁ hG₁ ≅ σ₂}
    {θ' : ∀ (r : ℕ) (y : TamePlanes M r) (X : Fin r → A.carrier),
      Ψ.functor.obj (σ.value.obj y X) ⟶ σ₂.value.obj (y.postcomp b) X}
    {m' : G.postcomp Ψ.functor ≅ G₁.precomp b} (hm' : IsOver b hG₁ e e₁ Ψ θ' m') {r : ℕ}
    {f : (unionModel.obj r).1 ⟶ M} {z : TamePlanes M r} (hf : (smoothUnionModel M).map r z = f)
    {z' : TamePlanes N r} (hz : z.postcomp b = z') (X : Fin r → A.carrier) :
    (m'.hom.hom.app (unionModel.obj r) f).app ((Q.mult r).obj X) ≫
        eqToHom (congrArg (fun f => (G₁.cocone.leg _ f).obj ((Q.mult r).obj X))
          ((congrArg (· ≫ b) hf.symm).trans ((smoothUnionModel_map_postcomp b z).symm.trans
            (congrArg ((smoothUnionModel N).map r) hz)))) ≫
          ((e₁.hom.iso r).hom.app ⟨z'⟩).app X =
      Ψ.functor.map (eqToHom (congrArg (fun f => (G.cocone.leg _ f).obj ((Q.mult r).obj X))
          hf.symm) ≫ ((e.hom.iso r).hom.app ⟨z⟩).app X) ≫
        θ' r z X ≫ (σ₂.value.cast hz rfl).hom := by
  subst hf hz
  simp only [eqToHom_refl, DiscSystem.Value.cast, eqToIso_refl, Iso.refl_hom]
  refine Eq.trans (congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_))
    ((hm' r z X).trans (congrArg₂ (fun p q => Ψ.functor.map p ≫ q) (Category.id_comp _).symm
      (Category.comp_id _).symm))
  exact (eq_eqToHom_app (congrArg (G₁.cocone.leg _) (smoothUnionModel_map_postcomp b z).symm)
    _).symm

/-- Isomorphisms over maps of surfaces compose to one over the composite. -/
theorem IsOver.comp
    {θ : ∀ (r : ℕ) (y : TamePlanes U r) (X : Fin r → A.carrier),
      Φ.functor.obj (σ₀.value.obj y X) ⟶ σ.value.obj (y.postcomp a) X}
    {θ' : ∀ (r : ℕ) (y : TamePlanes M r) (X : Fin r → A.carrier),
      Ψ.functor.obj (σ.value.obj y X) ⟶ σ₂.value.obj (y.postcomp b) X}
    {θ'' : ∀ (r : ℕ) (y : TamePlanes U r) (X : Fin r → A.carrier),
      Ω.functor.obj (σ₀.value.obj y X) ⟶ σ₂.value.obj (y.postcomp c) X}
    {m : G₀.postcomp Φ.functor ≅ G.precomp a} {m' : G.postcomp Ψ.functor ≅ G₂.precomp b}
    (hm : IsOver a hG e₀ e Φ θ m) (hm' : IsOver b hG₂ e e₂ Ψ θ' m')
    (h : ∀ r y X, θ'' r y X = φ.hom.app (σ₀.value.obj y X) ≫ Ψ.functor.map (θ r y X) ≫
      θ' r (y.postcomp a) X ≫ (σ₂.value.cast (postcomp_postcomp a b c hc y) rfl).hom) :
    IsOver c hG₂ e₀ e₂ Ω θ'' (overComp a b c hc φ m m') := by
  intro r y X
  rw [h r y X]
  exact over_rearrange Φ.functor Ψ.functor φ _ _ (hm r y X)
    (IsOver.move hG b hm' (smoothUnionModel_map_postcomp a y) (postcomp_postcomp a b c hc y) X)
    (eq_eqToHom_app _ _)
    ((congrArg₂ (· ≫ ·)
      (eqToHom_app (congrArg (G₂.cocone.leg (unionModel.obj r))
        ((congrArg (_ ≫ ·) hc.symm).trans (Category.assoc _ a b).symm)).symm _)
      (eq_eqToHom_app _ _)).trans (eqToHom_trans _ _))

end Comp

end FactorizationHomology.Bridge

end
