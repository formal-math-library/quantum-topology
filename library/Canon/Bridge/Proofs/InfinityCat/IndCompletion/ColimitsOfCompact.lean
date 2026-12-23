import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectingCriterion
import Canon.Bridge.Proofs.InfinityCat.IndCompletion.IndLocal
import Canon.Bridge.Proofs.InfinityCat.Presheaves.Presentation
import Canon.Lemmas.InfinityCat.LocalObjects.Colimits
import Canon.Lemmas.InfinityCat.LocalObjects.InvertingFunctors
import Canon.Lemmas.InfinityCat.OperadicNervePostcomp
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators

/-!
# Small colimits in Ind-categories

Let `D` be a small infinity-category, `κ` regular and `i : E ⟶ P(D)` a fully faithful functor from
a small infinity-category with colimits of the diagrams with fewer than `κ` cells, whose values
are `κ`-compact objects of `Ind_κ(D)` and reach the representables.  A colimit in `E` gives an
edge of presheaves from the colimit of the image to the image of the vertex.  The presheaves
local for these edges form a cocomplete reflective subcategory, generated under `κ`-filtered
colimits by the values of `i`; so it is `Ind_κ(D)`.

See more: Lurie, *Higher topos theory*, proof of Theorem 5.5.1.1.

## Main results

* `InfinityCat.isCardinalCompact_fullSubcomplex_of_closed`: compactness in a closed full part.
* `InfinityCat.hasSmallColimits_indCategory_of_compact`: cocompleteness of `Ind_κ(D)`.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open InfinityFoundations (IsYonedaEmbedding)

noncomputable section

namespace InfinityCat

/-- In a full part closed under small `κ`-filtered colimits an object compact in the whole is
compact. -/
theorem isCardinalCompact_fullSubcomplex_of_closed {X : SSet.{u}} [Quasicategory X]
    {P : Set (X _⦋0⦌)} {κ : Cardinal.{w}}
    (hX : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X),
      ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c)
    (hP : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ X)
      (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} κ K →
        SSet.IsColimitCocone c → (∀ k : K _⦋0⦌, p.app _ k ∈ P) → coconeApex c ∈ P)
    (x : (fullSubcomplex X P : SSet.{u}) _⦋0⦌) (hx : SSet.IsCardinalCompact.{w} κ x.1) :
    SSet.IsCardinalCompact.{w} κ x := by
  intro K hKs p c hK hc
  let i := (fullSubcomplex X P).ι
  obtain ⟨d, hd⟩ := hX K hKs (p ≫ i)
  have hi : MapsToColimit i c := mapsToColimit_fullSubcomplex_ι hd (hP K hKs _ d hK hd fun k ↦
    (vertex_mem_fullSubcomplex_iff _).1 (p.app _ k).2) hc
  exact (isFullInclusion_infinityCat_fullSubcomplex P).isWeakEquivalence_fst_comma
    (SSet.const_comp x i) (coconeHomotopy_coconeSpaceMap i c).symm _
    (hx K hKs (p ≫ i) ((coconeSpaceMap i p).app _ c) hK ((mapsToColimit_iff i c).1 hi))

variable {D : SSet.{w + 1}} [Quasicategory D] [∀ n, Small.{w} (D.obj n)]
  {E : SSet.{w + 1}} [Quasicategory E] [∀ n, Small.{w} (E.obj n)] {κ : Cardinal.{w}}

/-- **`Ind_κ(D)` is cocomplete** as soon as some of its `κ`-compact objects, among them the
representable ones, form a small category with colimits of diagrams with fewer than `κ` cells. -/
theorem hasSmallColimits_indCategory_of_compact (hκ : κ.IsRegular) {i : E ⟶ presheaves.{w} D}
    (hff : IsFullyFaithful i) (hcpt : ∀ e, SSet.IsCardinalCompact.{w} κ (i.app (op ⦋0⦌) e))
    (hind : ∀ e, i.app _ e ∈ (indCategory D κ hκ).obj (op ⦋0⦌))
    (hrep : ∀ G, presheaves.IsRepresentable G →
      ∃ e, (presheaves.{w} D).VertexIso G (i.app _ e))
    (hE : ∀ N : SSet.{w + 1}, HasCardinalLT (Σ n, N.nonDegenerate n) κ →
      HasColimitsOfShape N E) :
    HasSmallColimits.{w} (indCategory D κ hκ : SSet.{w + 1}) := by
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory D.op := JoyalHorn.quasicategory_op
  let P := presheaves.{w} D
  have : Quasicategory P := inferInstanceAs (Quasicategory (presheaves.{w} D))
  have hPcol : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ P),
      ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c := hasSmallColimits_presheaves D
  have hPshape : ∀ K : SSet.{w + 1}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K P :=
    fun K hK => hasColimitsOfShape_of_hasSmallColimits (hasSmallColimits_presheaves D) hK
  -- the edges
  obtain ⟨ι, T, hT, hTiso⟩ := exists_small_shapes.{w, w + 1} κ
  let Idx := Σ t : ι, Σ x : E _⦋0⦌, {k : T t ⊗ Δ[1] ⟶ E // IsColimitCocone k x}
  have hsmallT : ∀ t d, Small.{w} ((T t).obj d) := fun t => small_obj_of_hasCardinalLT (hT t)
  have hsmall : Small.{w} Idx := by
    have (t : ι) (x : E _⦋0⦌) : Small.{w} {k : T t ⊗ Δ[1] ⟶ E // IsColimitCocone k x} := by
      have : ∀ d, Small.{w} ((T t ⊗ Δ[1] : SSet.{w + 1}).obj d) := fun d =>
        small_obj_tensor (hsmallT t) (small_obj_stdSimplex 1) d
      exact small_of_injective
        (f := fun k d x => k.1.app d x) fun k k' h => Subtype.ext (SSet.hom_ext fun d =>
          ConcreteCategory.hom_ext _ _ fun x => congrFun (congrFun h d) x)
    infer_instance
  have hx : ∀ a : Idx, ι₁ ≫ a.2.2.1 ≫ i = SSet.const (i.app _ a.2.1) := fun a => by
    rw [reassoc_of% a.2.2.2.1, const_comp]
  choose hc c hhc₀ hhc using fun a : Idx => hPshape _ (hsmallT a.1) (ι₀ ≫ a.2.2.1 ≫ i)
  choose Q v hQ₀ hQ₁ hQb hQv _ using fun a : Idx =>
    exists_comparison (hhc a) (hhc a).1 (hx a) (hhc₀ a).symm
  let S : Set (P _⦋1⦌) := Set.range fun a => (v a).edge
  have hSsmall : Small.{w} S := small_range _
  have hlocal : ∀ z : P _⦋0⦌, IsLocalObject S z ↔ ∀ a : Idx,
      IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ P))
        (coneDesc (a.2.2.1 ≫ i) (i.app _ a.2.1) (hx a)) (coneBase (T a.1)) := fun z => by
    rw [isLocalObject_iff_isOrth, Set.forall_mem_range]
    refine forall_congr' fun a => ?_
    rw [← hQv a, ← hQ₁ a]
    exact ((LiftsHomotopiesFromOne.altSliceOver_forget z).isOrth_coneBase_iff (Q a) _ (hQb a)
      (hQ₀ a ▸ isOrth_coneBase (hc a) (c a) (hhc a) (hhc a).1 z)).symm
  have hvals : ∀ e, IsLocalObject S (i.app _ e) := fun e => (hlocal _).2 fun a => by
    have hk := a.2.2.2
    rw [← coneDesc_comp a.2.2.1 a.2.1 hk.1 i (hx a)]
    have := mono_coneBase (T a.1)
    exact (isOrth_comp_iff_of_isFullyFaithful hff e _ _).2 (isOrth_coneBase _ _ hk hk.1 e)
  have hends : ∀ s ∈ S, ∀ e : (Δ[1] : SSet.{w + 1}) _⦋0⦌, SSet.IsCardinalCompact.{w} κ
      ((SSet.yonedaEquiv.symm s).app (op ⦋0⦌) e) := by
    rintro _ ⟨a, rfl⟩ e
    obtain ⟨r, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
    revert r
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · rw [yonedaEquiv_symm_app_zero, (v a).src_eq]
      refine (hhc a).isCardinalCompact hκ (hT a.1) fun t => ?_
      rw [hhc₀ a, ← Category.assoc]
      exact hcpt _
    · rw [yonedaEquiv_symm_app_one, (v a).tgt_eq]
      exact hcpt _
  -- closure
  let Z : Set (P _⦋0⦌) := {z | IsLocalObject S z}
  have hclosed : ∀ (K : SSet.{w + 1}) (_ : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ P)
      (d : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{w} κ K → SSet.IsColimitCocone d →
        (∀ k : K _⦋0⦌, p.app _ k ∈ Z) → coconeApex d ∈ Z :=
    fun K hK p d hfil hd hk => isLocalObject_of_isColimitCocone hκ hends
      hfil (isColimitCocone_of_sset hd) fun k => by rw [ι₀_coconeCylinder]; exact hk k
  have hiso : ∀ {a b : P _⦋0⦌}, P.VertexIso a b → a ∈ Z → b ∈ Z := fun h ha =>
    of_vertexIso_of_filteredClosed (P := (· ∈ Z)) hclosed h ha
  have hrepZ : ∀ G, presheaves.IsRepresentable G → G ∈ Z := fun G hG => by
    obtain ⟨e, ⟨m⟩⟩ := hrep G hG
    exact hiso ⟨m.symm⟩ (hvals e)
  -- the reflective part
  obtain ⟨L, hL⟩ := exists_isLeftAdjoint_localSubcategory hκ hPshape hasSmallFillers_presheaves
    hends
  let Lc : SSet.{w + 1} := (fullSubcomplex P Z : SSet.{w + 1})
  have : Quasicategory Lc := quasicategory_fullSubcomplex Z
  have hLshape : ∀ K : SSet.{w + 1}, (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K Lc :=
    fun K hK => hasColimitsOfShape_of_isLeftAdjoint_ι hL (hPshape K hK)
  let i' : E ⟶ Lc := Subcomplex.lift i (range_le_fullSubcomplex i hvals)
  have hi' : i' ≫ (fullSubcomplex P Z).ι = i := Subcomplex.lift_ι _ _
  have hff' : IsFullyFaithful i' :=
    isFullyFaithful_of_fullInclusion (isFullInclusion_infinityCat_fullSubcomplex Z) (hi'.symm ▸ hff)
  let L' : P ⟶ Lc := L
  have hLι : AreNaturallyEquivalent (𝟙 Lc) ((fullSubcomplex P Z).ι ≫ L') :=
    areNaturallyEquivalent_ι_comp hL
  let P₁ : SSet.QCat.{w + 1} := ⟨P, inferInstance⟩
  let L₁ : SSet.QCat.{w + 1} := ⟨Lc, inferInstance⟩
  let F₁ : P₁ ⟶ L₁ := ObjectProperty.homMk L'
  let G₁ : L₁ ⟶ P₁ := ObjectProperty.homMk (fullSubcomplex P Z).ι
  obtain ⟨adj⟩ := IsLeftAdjoint.nonempty_adjunction (F := F₁) (G := G₁) hL
  have hLi : ∀ e, Lc.VertexIso (i'.app _ e) (L'.app _ (i.app _ e)) := fun e =>
    vertexIso_app_of_areNaturallyEquivalent hLι (i'.app _ e)
  -- the generators
  let V : Set (Lc _⦋0⦌) := {g | ∃ e, Lc.VertexIso g (i'.app _ e)}
  have hV : ∀ g ∈ V, SSet.IsCardinalCompact.{w} κ g := fun g ⟨e, he⟩ =>
    isCardinalCompact_of_vertexIso he
      (isCardinalCompact_fullSubcomplex_of_closed hPcol hclosed _ (hcpt e))
  have hVstab : ∀ (N : SSet.{w + 1}), HasCardinalLT (Σ n, N.nonDegenerate n) κ →
      ∀ (h : N ⊗ Δ[1] ⟶ Lc) (x : Lc _⦋0⦌), IsColimitCocone h x →
        (∀ k, (ι₀ ≫ h).app _ k ∈ V) → x ∈ V := by
    intro N hN h x hh hk
    obtain ⟨t, ⟨e⟩⟩ := hTiso N hN
    let p : N ⟶ Lc := ι₀ ≫ h
    obtain ⟨g, hg, -, -, G, -, hG⟩ := exists_isEquivalence_lift hff'
    let B : Set (Lc _⦋0⦌) :=
      {d | ∃ (a : E _⦋0⦌) (f : Edge (i'.app _ a) d), IsInvertibleEdge f}
    have hp : ∀ k, p.app _ k ∈ B := fun k => by
      obtain ⟨a, ⟨m⟩⟩ := hk k
      exact ⟨a, exists_isInvertibleEdge_of_iso m.symm⟩
    let p₀ : N ⟶ (fullSubcomplex Lc B : SSet.{w + 1}) :=
      Subcomplex.lift p (range_le_fullSubcomplex p hp)
    obtain ⟨k, a, hk₀, hka⟩ := hE (T t) (hT t) (e.inv ≫ p₀ ≫ G)
    let b : Idx := ⟨t, a, k, hka⟩
    have hg' : g ≫ (fullSubcomplex Lc B).ι = i' := hg
    have hq : AreNaturallyEquivalent (e.inv ≫ p₀ ≫ G ≫ i') (e.inv ≫ p) := by
      have := ((hG.comp_left (e.inv ≫ p₀)).comp_right (fullSubcomplex Lc B).ι)
      simpa only [Category.assoc, hg', Category.comp_id, Category.id_comp, p₀,
        Subcomplex.lift_ι] using this
    have hq' : AreNaturallyEquivalent (ι₀ ≫ hc b ≫ L') (e.inv ≫ p) := by
      refine AreNaturallyEquivalent.trans ?_ hq
      rw [← Category.assoc, hhc₀ b]
      have := (hLι.comp_left (ι₀ ≫ k ≫ i')).symm
      simp only [Category.assoc, Category.comp_id, reassoc_of% hi'] at this
      simp only [Category.assoc, b]
      simp only [reassoc_of% hk₀] at this ⊢
      exact this
    obtain ⟨h', h'₀, hh'⟩ := exists_isColimitCocone_of_areNaturallyEquivalent
      (adj.isColimitCocone_comp (hhc b)) hq'
    have hh₁ : IsColimitCocone (e.inv ▷ Δ[1] ≫ h) x := IsColimitCocone.iso_comp e.symm hh
    obtain ⟨m⟩ := hh₁.nonempty_iso_of_isIso hh' (p := e.inv ≫ p)
      (by rw [ι₀_comp_assoc]) h'₀ (Iso.refl _)
    have hv : IsInvertibleEdge ((v b).map L') := (isInvertibleEdge_iff_edge _).2
      (IsLeftAdjoint.isInvertibleEdge_app_of_mem hL ⟨b, rfl⟩)
    have := (isInvertibleEdge_iff_isIso_class _).1 hv
    obtain ⟨m'⟩ := hLi a
    exact ⟨a, ⟨m ≪≫ @asIso _ _ _ _ (Truncated.HomotopyCategory.homMk ((v b).map L').toTruncated)
      this ≪≫ m'.symm⟩⟩
  obtain ⟨j, hj⟩ := InfinityFoundations.exists_isYonedaEmbedding D
  let G₀ : Set (Lc _⦋0⦌) := Set.range fun d => L'.app _ (j.app _ d)
  have : Small.{w} G₀ := small_range _
  have hG₀ : G₀ ⊆ V := by
    rintro _ ⟨d, rfl⟩
    obtain ⟨a, ⟨m⟩⟩ := hrep _ (InfinityFoundations.isRepresentable_app_of_isYonedaEmbedding hj d)
    obtain ⟨m'⟩ := hLi a
    exact ⟨a, ⟨(HoCat.functor F₁).mapIso m ≪≫ m'.symm⟩⟩
  have hdet : DetectsInvertible G₀ := DetectsInvertible.of_generates fun x => by
    let h := KanExtensions.commaCone j x.1
    have hh : IsColimitCocone h x.1 := (isExtendedAt_proj_iff j x.1).1
      (InfinityFoundations.isExtendedAt_proj_of_isYonedaEmbedding hj x.1)
    obtain ⟨r⟩ := vertexIso_app_of_areNaturallyEquivalent hLι x
    obtain ⟨f, hf⟩ := exists_isInvertibleEdge_of_iso r.symm
    obtain ⟨h', h'₀, h'₁, hcls⟩ := MapEdge.exists_cls_eq
      (MapEdge.cls (h ≫ L') rfl (adj.isColimitCocone_comp hh).choose ≫ constCls _ f)
    refine ⟨_, h', (adj.isColimitCocone_comp hh).of_cls_comp_constCls_eq rfl _ h'₀ h'₁ f hf
      hcls.symm, fun k => ?_⟩
    rw [h'₀, ← Category.assoc, KanExtensions.ι₀_commaCone]
    exact ⟨_, rfl⟩
  -- generation
  have hfillL : HasSmallFillers.{w} Lc := hasSmallFillers_presheaves.fullSubcomplex Z
  obtain ⟨G, hGs, hG₀G, hGV, hGc⟩ :=
    exists_small_colimitClosed hκ hfillL hLshape V hVstab G₀ hG₀
  have hdetG : DetectsInvertible G := fun a b e he => hdet e fun s hs => he s (hG₀G hs)
  have hmem : ∀ z : P _⦋0⦌, z ∈ (indCategory D κ hκ).obj (op ⦋0⦌) ↔ z ∈ Z := fun z => by
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have h := hz (𝟙 _) (· ∈ Z) hrepZ hclosed
      rwa [op_id, Functor.map_id_apply] at h
    · intro q R hR hcl
      rw [Subsingleton.elim q (𝟙 _), op_id, Functor.map_id_apply]
      let x : Lc _⦋0⦌ := ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
      obtain ⟨K, hK, h, hKf, hh, hk⟩ :=
        exists_isColimitCocone_of_detecting hκ hfillL hLshape G (fun g hg => hV g (hGV hg))
          hGc hdetG x
      obtain ⟨cL, hcL, hax⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
      rw [← hcL, ← hax] at hh
      have hRk : ∀ k, R ((((ι₀ ≫ h)) ≫ (fullSubcomplex P Z).ι).app _ k) := fun k => by
        obtain ⟨a, ⟨m⟩⟩ := hGV (hk k)
        refine of_vertexIso_of_filteredClosed hcl ⟨((HoCat.functor G₁).mapIso m).symm⟩ ?_
        have := hind a (𝟙 _) R hR hcl
        rwa [op_id, Functor.map_id_apply] at this
      obtain ⟨d, hd⟩ := hPcol K hK ((ι₀ ≫ h) ≫ (fullSubcomplex P Z).ι)
      have hcP := (mapsToColimit_iff _ cL).1 (mapsToColimit_fullSubcomplex_ι hd
        (hclosed K hK _ d hKf hd fun k => (vertex_mem_fullSubcomplex_iff _).1
          ((ι₀ ≫ h).app _ k).2) hh.sset)
      have := hcl K hK _ _ hKf hcP hRk
      rwa [coconeApex_coconeSpaceMap, hax] at this
  have hS : (indCategory D κ hκ) = fullSubcomplex P Z := by
    ext n x
    refine ⟨fun h v => (hmem _).1 ((indCategory D κ hκ).map v.op h), fun h v => ?_⟩
    have h' := (hmem _).2 (h v) (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at h'
  rw [hS]
  exact hasSmallColimits_of_hasColimitsOfShape fun _ hK => hLshape _ hK

end InfinityCat

end
