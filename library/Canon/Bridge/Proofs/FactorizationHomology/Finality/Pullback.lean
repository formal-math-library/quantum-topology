import Canon.Bridge.Proofs.FactorizationHomology.Finality.HomEquivalence
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoveringHomotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.FinalOverBase
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InitialVertexExtension

/-!
# Pullbacks of right fibrations along equivalences

Cocones under equivalent vertices of a quasicategory agree, read over the quasicategory: the
cocone of the edge between the vertices is initial, and the cocones under its target move onto
those under its source along their contraction.  Hence a right fibration pulled back along a map
which is an equivalence on spaces of maps and essentially surjective projects finally over the
base.

## Main results

* `SSet.coconeSpace_o.exists_mapAlong_of_isEquivalenceEdge`
* `SSet.isWeakEquivalence_baseChange_pullback`

See more: Lurie, *Higher topos theory*, Proposition 4.1.2.10.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace SSet

variable {Sb S : SSet.{u}}

namespace baseChange

variable {W W' W'' B : SSet.{u}}

/-- Maps of base changes compose as the maps over the base do. -/
theorem mapAlong_comp {ω : W ⟶ S} {ω' : W' ⟶ S} {ω'' : W'' ⟶ S} (φ : W ⟶ W')
    (hφ : φ ≫ ω' = ω) (φ' : W' ⟶ W'') (hφ' : φ' ≫ ω'' = ω') (π : B ⟶ S)
    (h : (φ ≫ φ') ≫ ω'' = ω) :
    mapAlong (φ ≫ φ') h π = mapAlong φ hφ π ≫ mapAlong φ' hφ' π :=
  rfl

/-- The pullback of a map over the base reads as its base change along the composite. -/
theorem mapAlong_assoc {ω : W ⟶ S} {ω' : W' ⟶ S} (φ : W ⟶ W') (hφ : φ ≫ ω' = ω) (f : Sb ⟶ S)
    (ρ : B ⟶ Sb) :
    mapAlong (ω := (complex ω f).ι ≫ fst _ _) (ω' := (complex ω' f).ι ≫ fst _ _)
        (mapAlong φ hφ f) rfl ρ ≫ assoc ω' f ρ =
      assoc ω f ρ ≫ mapAlong φ hφ (ρ ≫ f) :=
  rfl

end baseChange

namespace coconeSpace_o

/-- Cocones under the target of an equivalence map, over the base, to those under its source by a
map which is a weak equivalence after every base change. -/
theorem exists_mapAlong_of_isEquivalenceEdge [Quasicategory S] {s b : (Δ[0] : SSet.{u}) ⟶ S}
    (e : Edge (yonedaEquiv s) (yonedaEquiv b)) (he : IsEquivalenceEdge_o e) :
    ∃ (ψ : coconeSpace_o b ⟶ coconeSpace_o s) (hψ : ψ ≫ apex s = apex b),
      ∀ {K : SSet.{u}} (π : K ⟶ S), Canon.IsWeakEquivalence (baseChange.mapAlong ψ hψ π) := by
  have hpt : ∀ x : S _⦋0⦌, yonedaEquiv (const x : (Δ[0] : SSet.{u}) ⟶ S) = x := fun x ↦
    (congrArg (fun g ↦ S.map g x) (Quiver.Hom.unop_inj
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans (S.map_id_apply _ x)
  let H : Homotopy s (const (yonedaEquiv b)) :=
    { h := snd _ _ ≫ yonedaEquiv.symm e.edge
      h₀ := by
        refine yonedaEquiv.injective (Eq.trans ?_ e.src_eq)
        rw [← Category.assoc, ι₀_snd, const_comp]
        refine (hpt _).trans (congrArg (fun g ↦ S.map g e.edge) (Quiver.Hom.unop_inj ?_))
        ext i : 3
        fin_cases i
        rfl
      h₁ := by
        refine yonedaEquiv.injective (Eq.trans ?_ (e.tgt_eq.trans (hpt _).symm))
        rw [← Category.assoc, ι₁_snd, const_comp]
        refine (hpt _).trans (congrArg (fun g ↦ S.map g e.edge) (Quiver.Hom.unop_inj ?_))
        ext i : 3
        fin_cases i
        rfl
      rel := by ext _ ⟨⟨_, h⟩, _⟩; exact h.elim }
  let η : (coconeSpace_o s) _⦋0⦌ := ofHomotopy H
  have hη : IsInitialVertex_o η := isColimitCocone_ofHomotopy_of_isTerminal
    stdSimplex.isTerminalObj₀ H (yonedaEquiv (𝟙 _)) (isEquivalenceEdge_of_edge_eq (e := e) (by
      refine Eq.symm (Eq.trans ?_ (yonedaEquiv.apply_symm_apply e.edge))
      refine congrArg ((yonedaEquiv.symm e.edge).app _) (stdSimplex.objEquiv.injective ?_)
      ext i : 3
      fin_cases i <;> rfl) he)
  let W := coconeSpace_o s
  let η₀ : (Δ[0] : SSet.{u}) ⟶ W := yonedaEquiv.symm η
  have hconst : ∀ A : SSet.{u}, (const η : A ⟶ W) = toPt_o A ≫ η₀ := fun A ↦
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      congrArg (fun g ↦ W.map g η) (Quiver.Hom.unop_inj
        (SimplexCategory.isTerminalZero.hom_ext _ _))
  have hη₀ : η₀ ≫ apex s = b :=
    (yonedaEquiv_symm_comp _ _).trans (yonedaEquiv.symm_apply_apply b)
  -- contract the cocones under the source to the edge
  obtain ⟨c, hc₀, hc₁, hc⟩ := exists_homotopy_of_isInitialVertex hη (Subcomplex.range η₀)
    (const η) (𝟙 W) (comp_const _ _) ((comp_const _ _).trans (by
      refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
      obtain ⟨y, hy⟩ := z.2
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (hconst _) m) z).trans
        ((congrArg (η₀.app m) (eq_of_stdSimplex_zero _ _)).trans hy)))
  have hcη : η₀ ▷ Δ[1] ≫ c = fst _ _ ≫ η₀ := SSet.hom_ext fun m ↦
    ConcreteCategory.hom_ext _ _ fun ⟨y, t⟩ ↦
      (ConcreteCategory.congr_hom (NatTrans.congr_app hc m)
        (((⟨η₀.app m y, y, rfl⟩ : (Subcomplex.range η₀ : SSet.{u}).obj m), t) :
          ((Subcomplex.range η₀ : SSet.{u}) ⊗ Δ[1]).obj m)).trans
        ((ConcreteCategory.congr_hom (NatTrans.congr_app (hconst _) m) _).trans
          (congrArg (η₀.app m) (eq_of_stdSimplex_zero _ _)))
  -- push it along the contraction of the cocones under the target
  obtain ⟨Φ, hΦ₀, hΦ⟩ := exists_lift_apex (F := s) (toPt_o _ ≫ η₀) (contraction b ≫ apex b) (by
    rw [← Category.assoc, ι₀_contraction, Category.assoc, constantCocone_apex, Category.assoc,
      hη₀])
  let ψ : coconeSpace_o b ⟶ W := ι₁ ≫ Φ
  have hψ : ψ ≫ apex s = apex b := by
    rw [Category.assoc, hΦ, ← Category.assoc, ι₁_contraction, Category.id_comp]
  refine ⟨ψ, hψ, fun {K} π ↦ baseChange.isWeakEquivalence_mapAlong ψ hψ
    (baseChange.preservesRightAnodyne_apex b) (baseChange.preservesRightAnodyne_apex s)
    (fun t ↦ ?_) π⟩
  obtain ⟨y, rfl⟩ : ∃ y, yonedaEquiv.symm y = t := ⟨_, yonedaEquiv.symm_apply_apply t⟩
  -- the slice over the vertex
  let P := overVertex.forget y
  have hP := isRightFibration_overVertex_forget y
  have hm : ∀ {V : SSet.{u}} (F : V ⟶ S), Canon.IsWeakEquivalence (baseChange.map (apex F)
      (π := yonedaEquiv.symm y) (π' := P) (overVertex.idAt y) (overVertex.idAt_forget y)) :=
    fun F ↦ .of_anodyne (anodyneExtensions_of_rightAnodyne
      (baseChange.preservesRightAnodyne_apex F _ _ _ _ (overVertex.rightAnodyne_idAt y)))
  refine (Canon.IsWeakEquivalence.comp_iff_left (hm s)).1 ?_
  change Canon.IsWeakEquivalence (baseChange.map (apex b) (π := yonedaEquiv.symm y) (π' := P)
    (overVertex.idAt y) (overVertex.idAt_forget y) ≫ baseChange.mapAlong ψ hψ P)
  refine (hm b).comp ((Canon.IsWeakEquivalence.comp_iff_right
    (isWeakEquivalence_fibreInclusion b hP)).1 ?_)
  -- on the fibre it is homotopic to the inclusion at the edge
  let F := vertexFibre P b
  let J₂ : (F : SSet.{u}) ⊗ Δ[1] ⟶ W := lift (toPt_o _ ≫ constantCocone b) (snd _ _) ≫ Φ
  have hJ : (fst _ _ ≫ F.ι) ≫ P = J₂ ≫ apex s := by
    have h₁ : F.ι ≫ P = toPt_o _ ≫ b := SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦
      let ⟨p, hp⟩ := z.2
      hp.symm.trans (congrArg (b.app m) (eq_of_stdSimplex_zero p ((toPt_o _).app m z)))
    have h₂ : lift (toPt_o _ ≫ constantCocone b) (snd (F : SSet.{u}) Δ[1]) =
        lift (toPt_o _) (snd _ _) ≫ constantCocone b ▷ Δ[1] := by
      ext1 <;> simp
    rw [Category.assoc, h₁, Category.assoc, hΦ, h₂, Category.assoc,
      reassoc_of% (constantCocone_contraction b), constantCocone_apex,
      CartesianMonoidalCategory.lift_fst_assoc, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (fst _ _ ≫ toPt_o _) (toPt_o _)]
  let J : (F : SSet.{u}) ⊗ Δ[1] ⟶ (baseChange.complex (apex s) P : SSet.{u}) :=
    Subcomplex.lift (lift (fst _ _ ≫ F.ι) J₂) (by
      rintro m - ⟨z, rfl⟩
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hJ m) z)
  refine (baseChange.isWeakEquivalence_fibreInclusion (apex s) hη₀ (hc₀.trans (hconst W)) hc₁ hcη
    hP).congr_isHomotopic (Canon.IsHomotopic.of_homotopy J ?_ ?_)
  · refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Subtype.ext (Prod.ext rfl ?_)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₀ m)
      ((constantCocone b).app m ((toPt_o (F : SSet.{u})).app m z))).trans
        (congrArg (η₀.app m) (eq_of_stdSimplex_zero _ _))
  · exact SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext (Prod.ext rfl rfl)

end coconeSpace_o

/-- A right fibration pulled back along a map which is an equivalence on spaces of maps and
essentially surjective projects finally over the base. -/
theorem isWeakEquivalence_baseChange_pullback [Quasicategory Sb] [Quasicategory S] {f : Sb ⟶ S}
    (hf : IsHomEquivalence f) (hs : IsEssentiallySurjective f) {K : SSet.{u}} {p : K ⟶ S}
    (hp : IsRightFibration_o p) {v : (baseChange.complex f p : SSet.{u}) ⟶ K}
    (hv : v = (baseChange.complex f p).ι ≫ fst _ _) (s : (Δ[0] : SSet.{u}) ⟶ S) :
    Canon.IsWeakEquivalence (baseChange.map (coconeSpace_o.apex s) (π := v ≫ p) v rfl) := by
  subst hv
  let Kb := baseChange.complex f p
  let v : (Kb : SSet.{u}) ⟶ K := Kb.ι ≫ fst _ _
  let pB : (Kb : SSet.{u}) ⟶ Sb := Kb.ι ≫ snd _ _
  have hpB : IsRightFibration_o pB := hp.of_isPullback (baseChange.isPullback f p).flip
  have hvp : v ≫ p = pB ≫ f :=
    SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2
  obtain ⟨y, e, he⟩ := hs (yonedaEquiv s)
  let b : (Δ[0] : SSet.{u}) ⟶ Sb := yonedaEquiv.symm y
  have hb : f.app _ y = yonedaEquiv (b ≫ f) := by
    rw [yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
  obtain ⟨ψ, hψ, hψw⟩ := coconeSpace_o.exists_mapAlong_of_isEquivalenceEdge
    (e.ofEq rfl hb) (isEquivalenceEdge_of_edge_eq (e := e) rfl he)
  let φ := coconeSpace_o.underMap f b ≫ baseChange.mapAlong ψ hψ f
  let ω := coconeSpace_o.apex s
  -- the cocones under the vertex are those under the base over the map
  have hφ : Canon.IsWeakEquivalence (baseChange.mapAlong φ
      (ω' := (baseChange.complex ω f).ι ≫ fst _ _) rfl pB) := by
    refine baseChange.isWeakEquivalence_mapAlong φ _ (baseChange.preservesRightAnodyne_apex b)
      (.pullback (baseChange.preservesRightAnodyne_apex s) f) (fun t ↦ ?_) pB
    refine (congrArg Canon.IsWeakEquivalence (baseChange.mapAlong_comp
      (coconeSpace_o.underMap f b) (coconeSpace_o.underMap_fst f b) (baseChange.mapAlong ψ hψ f)
      (ω'' := (baseChange.complex ω f).ι ≫ fst _ _) rfl t rfl)).mpr ?_
    refine (coconeSpace_o.isWeakEquivalence_mapAlong_underMap b hf t).comp
      ((Canon.IsWeakEquivalence.comp_iff_left
        (Canon.IsWeakEquivalence.of_isIso (baseChange.assoc ω f t))).1 ?_)
    refine (congrArg Canon.IsWeakEquivalence (baseChange.mapAlong_assoc ψ hψ f t)).mpr ?_
    exact (Canon.IsWeakEquivalence.of_isIso
      (baseChange.assoc (coconeSpace_o.apex (b ≫ f)) f t)).comp (hψw (t ≫ f))
  have hvw : ∀ π (h : v ≫ p = π), Canon.IsWeakEquivalence (baseChange.map ω (π := π) v h) →
      Canon.IsWeakEquivalence (baseChange.map ω (π := v ≫ p) v rfl) := fun π h hh ↦ by
    subst h
    exact hh
  refine hvw _ hvp ((Canon.IsWeakEquivalence.comp_iff_right
    ((hφ.comp (Canon.IsWeakEquivalence.of_isIso (baseChange.assoc ω f pB))))).1 ?_)
  refine (Canon.IsWeakEquivalence.comp_iff_right
    (coconeSpace_o.isWeakEquivalence_fibreInclusion b hpB)).1 ?_
  -- the fibres over the vertex and over its image are one
  let r : (vertexFibre pB b : SSet.{u}) ⟶ (vertexFibre p (b ≫ f) : SSet.{u}) :=
    Subcomplex.lift ((vertexFibre pB b).ι ≫ v) (by
      rintro m - ⟨z, rfl⟩
      obtain ⟨c, hc⟩ := z.2
      exact ⟨c, (congrArg (f.app m) hc).trans z.1.2.symm⟩)
  have : IsIso r := by
    have : ∀ m, IsIso (r.app m) := fun m ↦ (isIso_iff_bijective _).2
      ⟨fun ⟨⟨⟨k, x⟩, hx⟩, c, hc⟩ ⟨⟨⟨k', x'⟩, hx'⟩, c', hc'⟩ h ↦ by
        obtain rfl : k = k' := congrArg Subtype.val h
        obtain rfl : x = x' :=
          hc.symm.trans ((congrArg (b.app m) (eq_of_stdSimplex_zero c c')).trans hc')
        rfl, fun ⟨k, c, hc⟩ ↦ ⟨⟨⟨(k, b.app m c), hc.symm⟩, c, rfl⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have w : baseChange.fibreInclusion (coconeSpace_o.apex b) (coconeSpace_o.constantCocone_apex b)
      pB ≫ (baseChange.mapAlong φ (ω' := (baseChange.complex ω f).ι ≫ fst _ _) rfl pB ≫
        baseChange.assoc ω f pB) ≫ baseChange.map ω (π := pB ≫ f) v hvp =
      r ≫ baseChange.fibreInclusion (coconeSpace_o.apex (b ≫ f))
        (coconeSpace_o.constantCocone_apex (b ≫ f)) p ≫ baseChange.mapAlong ψ hψ p := by
    refine SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    change (v.app m z.1, ψ.app m ((coconeSpace_o.map b f).app m
        ((coconeSpace_o.constantCocone b).app m ((toPt_o _).app m z)))) =
      (v.app m z.1, ψ.app m ((coconeSpace_o.constantCocone (b ≫ f)).app m
        ((toPt_o _).app m (r.app m z))))
    rw [eq_of_stdSimplex_zero ((toPt_o _).app m (r.app m z)) ((toPt_o _).app m z)]
    exact congrArg (fun c ↦ (v.app m z.1, ψ.app m c)) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (coconeSpace_o.constantCocone_map f b) m) _)
  refine (congrArg Canon.IsWeakEquivalence w).mpr ?_
  exact (Canon.IsWeakEquivalence.of_isIso r).comp
    ((coconeSpace_o.isWeakEquivalence_fibreInclusion (b ≫ f) hp).comp (hψw p))

end SSet
