/-
The values at the members of families of surfaces.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Families.Lift
import Canon.Bridge.Proofs.FactorizationHomology.Families.MultiOn
import Canon.Bridge.Proofs.FactorizationHomology.Families.SingleRestrict
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.ReadUniversal
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.SurfaceDiscs
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Surfaces
import Canon.Bridge.Proofs.FactorizationHomology.MultilinearColimit.Universal
import Canon.Bridge.Proofs.FactorizationHomology.Value.UniversalValues

/-!
# Values at the members

* `FamPseudo.Member M`: a category with a cocone on the families over the surface, read at a
  small surface on its unions of smooth discs through a universal functor.
* `FamPseudo.exists_member`, `FamPseudo.exists_member_of_isDiskUnion`: there is one at every
  surface, at a union of planes with the value of the data and the identity as leg at it.
-/

open CategoryTheory CategoryTheory.Limits InfinityCat
open scoped CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

namespace FactorizationHomology.Bridge

universe w

open PrTensor PrTensor.PrOp.Fam OperadicNerve Canon.PresentableLinearCategory

namespace FamPseudo

variable {k : Type w} [CommRing k] {V : DiskPseudo.{w} k}

section Small

variable (M : Surface.{w + 1} false) [Small.{w} M]

/-- The small copy of a small surface. -/
abbrev smallCopy : M ≃ₜ Shrink.{w} M :=
  Shrink.homeomorph M

/-- The unions of smooth discs of a small surface. -/
abbrev discReps :
    DiskFunctor.Representatives (Surface.IsDiskUnion false) M (SmoothDiscs (smallCopy M)) :=
  smoothDiscsRepresentatives (smallCopy M)

variable (V)

/-- The diagram of the values at the unions of smooth discs. -/
abbrev discDiagram :=
  V.surfaceStructure.diagram (discReps M) (smoothDiscs_le_iff (smallCopy M))

variable {V M}

/-- The morphism of an inclusion of unions of smooth discs. -/
abbrev discHom {U U' : SmoothDiscs (smallCopy M)} (h : U ≤ U') :
    ((discReps M).obj U).1 ⟶ ((discReps M).obj U').1 :=
  DiskFunctor.LinearStructure.arrow (discReps M) (smoothDiscs_le_iff (smallCopy M)) h

theorem discHom_incl {U U' : SmoothDiscs (smallCopy M)} (h : U ≤ U') :
    discHom h ≫ (discReps M).incl U' = (discReps M).incl U :=
  DiskFunctor.LinearStructure.arrow_incl (discReps M) (smoothDiscs_le_iff (smallCopy M)) h

/-- A cocone at the one-member family read on the unions of smooth discs through a universal
functor. -/
structure Chart {D : Pr.{w, w, w + 1} k}
    (lift : V.diskFunctor.PathCocone (surfSingle M) D.carrier) where
  /-- The universal functor. -/
  T : Glued (discDiagram V M) ⥤ D.carrier
  isUniversal : IsUniversal (glueTests (discDiagram V M)) (idTests D) T
  /-- The leg at a union of smooth discs. -/
  iso : ∀ U, lift.cocone.leg (diskSingle ((discReps M).obj U))
      (Mfld2Op.singleHom ((discReps M).incl U)) ≅
    V.eval ((discReps M).obj U) ⋙ glue (discDiagram V M) U ⋙ T
  iso_natural : ∀ {U U'} (h : U ≤ U') (x : (V.obj (diskSingle ((discReps M).obj U))).total),
    (lift.cocone.cell (D := diskSingle ((discReps M).obj U))
        (D' := diskSingle ((discReps M).obj U')) (Mfld2Op.singleHom (discHom h))
        (Mfld2Op.singleHom ((discReps M).incl U')) (Mfld2Op.singleHom ((discReps M).incl U))
        (singleHom_comp_eq (discHom_incl h))).hom.app x ≫ (iso U').hom.app _ =
      (iso U).hom.app x ≫
        T.map (glueArrow (F := discDiagram V M) (homOfLE h)
          ((V.eval ((discReps M).obj U)).obj x)).hom ≫
        T.map ((glue (discDiagram V M) U').map (eqToHom (V.eval_map_singleHom
          (Mfld2Op.singleHom (discHom h)) (discHom h) rfl x)))

end Small

variable (V)

/-- The value at a surface, with its cocone on the families over it. -/
structure Member (M : Surface.{w + 1} false) where
  /-- The category. -/
  value : Pr.{w, w, w + 1} k
  /-- The cocone. -/
  lift : V.diskFunctor.PathCocone (surfSingle M) value.carrier
  isMultiOn : ∀ (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle M),
    IsMultiOn (fun i => Fam.Hom.index f i = some (0 : Fin 1)) (lift.cocone.leg D f)
  /-- At a small surface it is read on the unions of smooth discs. -/
  chart : ∀ [Small.{w} M], Chart lift
  /-- At a small surface it is universal on the unions of planes. -/
  isUniversal : ∀ [Small.{w} M], V.surfaceStructure.IsUniversal
    (D := asPresentable value) (singleRestrict lift)
  isZeroCat : IsLargeSurface.{w + 1, w} M → IsZeroCat value.carrier

variable {V}

theorem isMultiOn_eval_comp (K : DiskSurf.{w}) {E : Pr.{w, w, w + 1} k}
    (L : (V.value K.1 K.2).carrier ⥤ E.carrier) (hL : Canon.IsCocontinuousLinear k L) :
    IsMultiOn (A := V.obj (diskSingle K)) (fun _ => True) (V.eval K ⋙ L) :=
  ⟨Hom.ofFunctor L ⟨hL.additive, hL.linear, hL.preservesColimits⟩,
    fun _ => iff_of_true (congrArg some (Subsingleton.elim (α := Fin 1) _ _)) trivial, ⟨Iso.refl _⟩⟩

/-- The legs at families follow from those at one-member families. -/
theorem isMultiOn_of_single {M : Surface.{w + 1} false} {E : Pr.{w, w, w + 1} k}
    (S : V.diskFunctor.SliceCocone (surfSingle M) E.carrier)
    (hS : ∀ (K : DiskSurf.{w}) (e : K.1 ⟶ M),
      IsMultiOn (fun _ => True) (S.leg (diskSingle K) (Mfld2Op.singleHom e)))
    (D : DiskFam.{w}) (f : D.1 ⟶ surfSingle M) :
    IsMultiOn (fun i => Fam.Hom.index f i = some (0 : Fin 1)) (S.leg D f) := by
  refine ((hS _ _).comp ((V.val D (diskSingle (unionFactor D f).1)).obj ⟨toUnion D f⟩)
    fun i => ?_).of_iso
    (S.cell (D' := diskSingle (unionFactor D f).1) (toUnion D f) _ f (toUnion_comp D f)).symm
  rw [V.index_val, index_toUnion]
  exact ⟨fun h => ⟨0, h, trivial⟩,
    fun ⟨j, h, _⟩ => h.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))⟩

/-- The inverse of an equivalence is universal as well. -/
theorem isUniversal_of_isEquivalence {D D' : Pr.{w, w, w + 1} k} (Φ : D.carrier ⥤ D'.carrier)
    [Φ.IsEquivalence] (hΦ : Canon.IsCocontinuousLinear k Φ) :
    IsUniversal (idTests D) (idTests D') Φ := by
  have := hΦ.additive
  have := hΦ.linear
  have := hΦ.preservesColimits
  have : Φ.asEquivalence.functor.Additive := hΦ.additive
  have : Φ.asEquivalence.functor.Linear k := hΦ.linear
  have : Φ.asEquivalence.inverse.Additive := Equivalence.inverse_additive _
  refine IsUniversal.of_equivalence Φ.asEquivalence fun E G => ?_
  rw [isTested_id_iff, isTested_id_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨_, _, _⟩ := h
  · exact ⟨inferInstanceAs (Φ ⋙ G).Additive, inferInstanceAs ((Φ ⋙ G).Linear k),
      inferInstanceAs (PreservesColimitsOfSize.{w, w} (Φ ⋙ G))⟩
  · exact isCocontinuousLinear_of_iso (Φ.asEquivalence.invFunIdAssoc G)
      ⟨inferInstance, inferInstance, inferInstance⟩

variable {M : Surface.{w + 1} false}

/-- The legs at the unions of planes of a cocone lifted to the families. -/
def liftLegIso {E : Type (w + 1)} [Category.{w} E] (G : V.surfaceFunctor.PathCocone M E)
    (S : V.diskFunctor.PathCocone (surfSingle M) E)
    (i₀ : ((singleRepresentatives M).restriction V.diskFunctor E).obj S.cocone ≅ singleCocone G)
    (K : DiskSurf.{w}) (e : K.1 ⟶ M) :
    (singleRestrict S).cocone.leg K e ≅ G.cocone.leg K e :=
  Functor.isoWhiskerLeft (V.diag K) (legIso G S.cocone i₀ K e) ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _)
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm

/-- A cocone lifted to the families restricts to the cocone. -/
def singleRestrictLift {E : Type (w + 1)} [Category.{w} E] (G : V.surfaceFunctor.PathCocone M E)
    (S : V.diskFunctor.PathCocone (surfSingle M) E)
    (i₀ : ((singleRepresentatives M).restriction V.diskFunctor E).obj S.cocone ≅ singleCocone G) :
    singleRestrict S ≅ G :=
  let e := liftLegIso G S i₀
  have comm : ∀ {K K' : DiskSurf.{w}} (a : K.1 ⟶ K'.1) (f' : K'.1 ⟶ M) (f : K.1 ⟶ M)
      (h : a ≫ f' = f), (e K f).hom ≫ (G.cocone.cell a f' f h).hom =
        ((singleRestrict S).cocone.cell a f' f h).hom ≫
          Functor.whiskerLeft ((V.surfaceFunctor.map K K').obj ⟨a⟩) (e K' f').hom :=
    fun {K K'} a f' f h => NatTrans.ext (funext fun x =>
      square (legIso_natural G S.cocone i₀ (a := Mfld2Op.singleHom a) rfl h (singleHom_comp_eq h)
          ((V.diag K).obj x))
        (oneMemberCocone.eq_natural (legIso G S.cocone i₀ K' f').hom (V.eval_diag_obj K' _).symm)
        (eqToHom_map _ _) (Category.comp_id _) (Category.comp_id _))
  DiskFunctor.PathCocone.isoMk e comm fun K {_ _} γ =>
    (diskShrinkSystem V.surfaceFunctor M).move_comp_app
      (⟨fun K f => (e K f).hom, comm⟩ : (singleRestrict S).cocone ⟶ G.cocone)
      (singleRestrict S).action G.action K γ
where
  square {A : Type (w + 1)} [Category.{w} A] {o g g₁ b b' c : A} {cS : o ⟶ b} {l' : b ⟶ c}
      {l : o ⟶ g} {cG : g ⟶ g₁} {le : g₁ ⟶ c} {p : g₁ = c} {e : b = b'} {m : b' ⟶ g₁}
      {q : c = g₁} {u : o ⟶ g} {v : b' ⟶ g₁}
      (h₁ : cS ≫ l' = l ≫ cG ≫ le) (h₂ : eqToHom e ≫ m = l' ≫ eqToHom q)
      (hle : le = eqToHom p) (hu : u = l) (hv : v = m) :
      u ≫ cG = (cS ≫ eqToHom e) ≫ v := by
    subst hle hu hv
    rw [Category.assoc, h₂, reassoc_of% h₁, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- A bicolimit over the unions of smooth discs and an equivalence give a value with the cocone
read from theirs. -/
theorem exists_member_of_bicolimit [Small.{w} M]
    {D₀ D : Canon.PresentableLinearCategory.{w, w, w + 1} k}
    {σ : discDiagram V M ⟶ Canon.constPseudofunctor _ D₀} (hσ : Canon.IsBicolimit σ) (Φ : D₀ ⟶ D)
    [Φ.functor.IsEquivalence] (G : V.surfaceFunctor.PathCocone M D.carrier)
    (hG : V.surfaceStructure.IsUniversal G)
    (i : ((discReps M).restriction V.surfaceFunctor D.carrier).obj G.cocone ≅
      (DiskFunctor.Representatives.Cocone.ofDiagramCocone V.surfaceStructure
        (smoothDiscs_le_iff (smallCopy M)) σ).postcomp Φ.functor) :
    ∃ (m : V.Member M) (S : V.diskFunctor.PathCocone (surfSingle M) D.carrier),
      (⟨m.value, m.lift⟩ : Σ E : Pr.{w, w, w + 1} k,
        V.diskFunctor.PathCocone (surfSingle M) E.carrier) = ⟨toPr D, S⟩ ∧
      ∀ (K : DiskSurf.{w}) (e : K.1 ⟶ M),
        Nonempty (S.cocone.leg (diskSingle K) (Mfld2Op.singleHom e) ≅
          V.eval K ⋙ G.cocone.leg K e) := by
  obtain ⟨⟨S, i₀⟩⟩ := exists_memberLift G
  have hΦ : Canon.IsCocontinuousLinear k Φ.functor :=
    ⟨Φ.additive, Φ.linear, Φ.preservesColimits⟩
  let T : Glued (discDiagram V M) ⥤ D.carrier := glueDescend σ ⋙ Φ.functor
  have hT : IsUniversal (glueTests (discDiagram V M)) (idTests (toPr D)) T :=
    (isUniversal_glueDescend hσ).comp (isUniversal_of_isEquivalence (D := toPr D₀) (D' := toPr D)
      Φ.functor hΦ)
  let j (U : SmoothDiscs (smallCopy M)) :
      G.cocone.leg ((discReps M).obj U) ((discReps M).incl U) ≅
        glue (discDiagram V M) U ⋙ T :=
    DiskFunctor.Representatives.Cocone.appIso i U ≪≫
      NatIso.ofComponents (fun _ => Iso.refl _) fun u => (Category.comp_id _).trans
        ((congrArg Φ.functor.map (glueDescend_map_glue σ u).symm).trans (Category.id_comp _).symm)
  refine ⟨{ value := toPr D
            lift := S
            isMultiOn := isMultiOn_of_single (E := toPr D) S.cocone fun K e =>
              (isMultiOn_eval_comp K (E := toPr D) (G.cocone.leg K e)
                ⟨(hG.isLinearLeg K e).additive, (hG.isLinearLeg K e).linear,
                  (hG.isLinearLeg K e).preservesColimits⟩).of_iso
                (legIso G S.cocone i₀ K e).symm
            chart := @fun _ =>
              { T := T
                isUniversal := hT
                iso := fun U => legIso G S.cocone i₀ _ _ ≪≫
                  Functor.isoWhiskerLeft (V.eval ((discReps M).obj U)) (j U)
                iso_natural := fun {U U'} h x => ?_ }
            isUniversal := @fun _ => hG.of_inverse (𝟙 D)
              (inferInstanceAs (𝟭 D.carrier).IsEquivalence) (𝟙 D)
              (G.postcompId ≪≫ (singleRestrictLift G S i₀).symm)
              ((singleRestrict S).postcompId ≪≫ singleRestrictLift G S i₀)
            isZeroCat := fun h => (h inferInstance).elim }, S, rfl,
    fun K e => ⟨legIso G S.cocone i₀ K e⟩⟩
  have h₁ := legIso_natural G S.cocone i₀ (a := Mfld2Op.singleHom (discHom h)) rfl
    (discHom_incl h) (singleHom_comp_eq (discHom_incl h)) x
  have h₂ := NatTrans.congr_app (i.hom.comm (discHom h) (discHom_incl h))
    ((V.eval ((discReps M).obj U)).obj x)
  have h₃ : (((DiskFunctor.Representatives.Cocone.ofDiagramCocone V.surfaceStructure
        (smoothDiscs_le_iff (smallCopy M)) σ).postcomp Φ.functor).iso (discHom h)
        (discHom_incl h)).hom.app ((V.eval ((discReps M).obj U)).obj x) =
      T.map (glueArrow (F := discDiagram V M) (homOfLE h)
        ((V.eval ((discReps M).obj U)).obj x)).hom := by
    exact (DiskFunctor.Representatives.Cocone.postcomp_iso_app _ _ _ _ _).trans
      (congrArg Φ.functor.map
      ((DiskFunctor.Representatives.Cocone.ofDiagramCocone_iso V.surfaceStructure
        (smoothDiscs_le_iff (smallCopy M)) σ (homOfLE h) _).trans
          (glueDescend_map_glueArrow σ _ _).symm))
  have h₄ := (j U').hom.naturality (eqToHom (V.eval_map_singleHom
    (Mfld2Op.singleHom (discHom h)) (discHom h) rfl x))
  exact chart_paste h₁ (((congrArg (· ≫ _) (Category.comp_id _)).trans h₂).trans
    (congrArg (_ ≫ ·) (Category.comp_id _).symm)) h₃ h₄
where
  chart_paste {A : Type (w + 1)} [Category.{w} A] {s₀ s₁ g₀ g₁ g₂ t₀ t₂ t₃ : A}
      {cS : s₀ ⟶ s₁} {i₁ : s₁ ⟶ g₂} {i₀ : s₀ ⟶ g₀} {cG : g₀ ⟶ g₁} {le : g₁ ⟶ g₂}
      {j₀ : g₀ ⟶ t₀} {Y : t₀ ⟶ t₂} {j₁ : g₁ ⟶ t₂} {j₂ : g₂ ⟶ t₃}
      {eT : t₂ ⟶ t₃} {Y' : t₀ ⟶ t₂}
      (h₁ : cS ≫ i₁ = i₀ ≫ cG ≫ le) (h₂ : j₀ ≫ Y = cG ≫ j₁) (h₃ : Y = Y')
      (h₄ : le ≫ j₂ = j₁ ≫ eT) : cS ≫ i₁ ≫ j₂ = (i₀ ≫ j₀) ≫ Y' ≫ eT := by
    subst h₃
    rw [reassoc_of% h₁, h₄, Category.assoc, reassoc_of% h₂]

/-- At a small surface there is a value. -/
theorem exists_member_of_small [Small.{w} M] : Nonempty (V.Member M) := by
  obtain ⟨D, σ, hσ⟩ := exists_isBicolimit (discDiagram V M)
  let ψ := DiskFunctor.Representatives.Cocone.ofDiagramCocone V.surfaceStructure
    (smoothDiscs_le_iff (smallCopy M)) σ
  let G₀ := ((discReps M).restriction V.surfaceFunctor D.carrier).objPreimage ψ
  let G : V.surfaceFunctor.PathCocone M D.carrier :=
    ⟨G₀, (diskShrinkSystem V.surfaceFunctor M).pathAction G₀⟩
  let i₀ := ((discReps M).restriction V.surfaceFunctor D.carrier).objObjPreimageIso ψ
  have : (𝟙 D : D ⟶ D).functor.IsEquivalence := inferInstanceAs (𝟭 D.carrier).IsEquivalence
  obtain ⟨m, -⟩ := exists_member_of_bicolimit hσ (𝟙 D) G
    (DiskFunctor.LinearStructure.isUniversal_of_restriction (smoothDiscs_le_iff (smallCopy M))
      (diskShrinkSystem V.surfaceFunctor M) hσ G i₀)
    (i₀ ≪≫ DiskFunctor.Representatives.Cocone.isoMk (fun _ => (Functor.rightUnitor _).symm)
      fun {U U'} a w => NatTrans.ext (funext fun x => (Category.id_comp _).trans
        ((DiskFunctor.Representatives.Cocone.postcomp_iso_app ψ _ a w x).trans
          (Category.comp_id _).symm)))
  exact ⟨m⟩

/-- The value at a union of planes is that of the data and the leg at it is the only coordinate. -/
def Member.IsTaut (m : V.Member M) (hM : M.IsDiskUnion false) : Prop :=
  ∃ L : (V.obj (diskSingle ⟨M, hM⟩)).total ⥤ (V.value M hM).carrier,
    (⟨m.value, m.lift.cocone.leg (diskSingle ⟨M, hM⟩) (𝟙 (surfSingle M))⟩ :
      Σ E : Pr.{w, w, w + 1} k, (V.obj (diskSingle ⟨M, hM⟩)).total ⥤ E.carrier) =
        ⟨V.value M hM, L⟩ ∧ Nonempty (L ≅ V.eval ⟨M, hM⟩)

theorem Member.IsTaut.value_eq {m : V.Member M} {hM : M.IsDiskUnion false} (h : m.IsTaut hM) :
    m.value = V.value M hM := by
  obtain ⟨L, e, -⟩ := h
  exact congrArg Sigma.fst e

/-- At a union of planes there is a value which is that of the data, with the only coordinate as
leg. -/
theorem exists_member_of_isDiskUnion (hM : M.IsDiskUnion false) :
    ∃ m : V.Member M, m.IsTaut hM := by
  have : Small.{w} M := hM.small
  obtain ⟨D, σ, hσ⟩ := exists_isBicolimit (discDiagram V M)
  let ψ := DiskFunctor.Representatives.Cocone.ofDiagramCocone V.surfaceStructure
    (smoothDiscs_le_iff (smallCopy M)) σ
  let G₀ := ((discReps M).restriction V.surfaceFunctor D.carrier).objPreimage ψ
  let G : V.surfaceFunctor.PathCocone M D.carrier :=
    ⟨G₀, (diskShrinkSystem V.surfaceFunctor M).pathAction G₀⟩
  let i₀ := ((discReps M).restriction V.surfaceFunctor D.carrier).objObjPreimageIso ψ
  have hG : V.surfaceStructure.IsUniversal G :=
    DiskFunctor.LinearStructure.isUniversal_of_restriction (smoothDiscs_le_iff (smallCopy M))
      (diskShrinkSystem V.surfaceFunctor M) hσ G i₀
  have hT := DiskFunctor.LinearStructure.isUniversal_tautCocone (L := V.surfaceStructure) ⟨M, hM⟩
  obtain ⟨Φ, hΦ, ⟨e⟩⟩ := hG.exists_equivalence_iso hT
  obtain ⟨m, S, hm, hS⟩ := exists_member_of_bicolimit hσ Φ (V.surfaceFunctor.tautCocone ⟨M, hM⟩) hT
    (((discReps M).restriction V.surfaceFunctor _).mapIso
        { hom := e.inv.hom
          inv := e.hom.hom
          hom_inv_id := DiskFunctor.SliceCocone.hom_ext fun X f =>
            (DiskFunctor.PathCocone.appIso e X f).inv_hom_id
          inv_hom_id := DiskFunctor.SliceCocone.hom_ext fun X f =>
            (DiskFunctor.PathCocone.appIso e X f).hom_inv_id } ≪≫
      DiskFunctor.Representatives.Cocone.postcompIso i₀ Φ.functor)
  refine ⟨m, S.cocone.leg (diskSingle ⟨M, hM⟩) (𝟙 _), congrArg
    (fun p : Σ E : Pr.{w, w, w + 1} k, V.diskFunctor.PathCocone (surfSingle M) E.carrier =>
      (⟨p.1, p.2.cocone.leg (diskSingle ⟨M, hM⟩) (𝟙 _)⟩ : Σ E : Pr.{w, w, w + 1} k,
        (V.obj (diskSingle ⟨M, hM⟩)).total ⥤ E.carrier)) hm, ?_⟩
  obtain ⟨i⟩ := hS ⟨M, hM⟩ (𝟙 M)
  exact ⟨eqToIso (congrArg (S.cocone.leg (diskSingle ⟨M, hM⟩)) (singleHom_id M).symm) ≪≫ i ≪≫
    Functor.isoWhiskerLeft _ (V.surfaceFunctor.mapId ⟨M, hM⟩) ≪≫ Functor.rightUnitor _⟩

/-- At a large surface the value is zero. -/
theorem exists_member_of_large (hM : IsLargeSurface.{w + 1, w} M) : Nonempty (V.Member M) :=
  ⟨{ value := PrCat.zero k
     lift := DiskFunctor.LinearStructure.zeroCocone V.diskFunctor (surfSingle M)
     isMultiOn := fun _ _ => isMultiOn_of_subsingleton isZeroCat_zero.subsingleton
       isZeroCat_zero.subsingleton_hom _ _
     chart := @fun h => absurd h hM
     isUniversal := @fun h => absurd h hM
     isZeroCat := fun _ => isZeroCat_zero }⟩

/-- At every surface there is a value. -/
theorem exists_member (V : DiskPseudo.{w} k) (M : Surface.{w + 1} false) : Nonempty (V.Member M) :=
  (em (Small.{w} M)).elim (fun _ => exists_member_of_small) exists_member_of_large

end FamPseudo

end FactorizationHomology.Bridge

end
