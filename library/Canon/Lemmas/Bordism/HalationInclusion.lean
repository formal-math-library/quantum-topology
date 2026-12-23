import Canon.Lemmas.Bordism.HalationGerm

/-!
# Maps between systems of neighbourhoods made from smooth maps

A smooth map from a neighbourhood of `X` in `Y₁` to `Y₂` that restricts on `X` to the embedding
of `X` in `Y₂` gives a map, under `X`, from the pro-manifold of neighbourhoods of `X` in `Y₁` to
that of `X` in `Y₂`, and this map is induced by the smooth map. Read between the presentation of
the first halation by itself and that of the second by an equal inclusion, it is the same map.
A map between two such pro-manifolds is determined by a smooth map that induces it.
-/

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace
open scoped ContDiff Topology

noncomputable section

namespace ProManifold

/-- For an inclusion `f` of `X` presented by itself and the inclusion `f ≫ i`, equal to `f'`,
presented by `f'`, the map `i` between the two is presented by `i`. -/
theorem refl_inv_right_comp_eqToIso_hom_right {X : SmoothManifoldCat} {P Q : ProManifold}
    (f : ProManifold.of X ⟶ P) (i : P ⟶ Q) {f' : ProManifold.of X ⟶ Q} (h : f ≫ i = f') :
    (Iso.refl (Under.mk f)).inv.right ≫ i ≫ (eqToIso (congrArg Under.mk h)).hom.right = i := by
  subst h
  exact (Category.id_comp _).trans (Category.comp_id _)

end ProManifold

namespace SmoothManifoldCat.InteriorEmbedding

variable {X Y₁ Y₂ : SmoothManifoldCat}

/-- A smooth map `j` from a neighbourhood `U₁` of `X` in `Y₁` to `Y₂` that restricts on `X` to the
embedding of `X` in `Y₂` induces a map of pro-manifolds under `X` from the neighbourhoods of `X`
in `Y₁` to the neighbourhoods of `X` in `Y₂`. -/
theorem exists_hom_isInducedBy (e₁ : X.InteriorEmbedding Y₁) (e₂ : X.InteriorEmbedding Y₂)
    (U₁ : e₁.NbhdIndex) (j : Y₁.ofOpens U₁.1 ⟶ Y₂)
    (hj : ∀ x, j.1 ⟨e₁.toFun x, U₁.2.1 ⟨x, rfl⟩⟩ = e₂.toFun x) :
    ∃ φ : e₁.nbhd ⟶ e₂.nbhd, e₁.toNbhd ≫ φ = e₂.toNbhd ∧ e₁.IsInducedBy e₂ φ U₁ j := by
  let := (Y₁.ofOpens U₁.1).chartedSpace
  have := (Y₁.ofOpens U₁.1).isManifold
  have hcont : Continuous j.1 := j.2.continuous
  let W : e₂.NbhdIndex → e₁.NbhdIndex := fun V =>
    ⟨⟨Subtype.val '' (j.1 ⁻¹' (V.1 : Set Y₂.M)),
      U₁.1.isOpen.isOpenMap_subtype_val _ (V.1.isOpen.preimage hcont)⟩,
      fun _ ⟨x, hx⟩ => hx ▸ ⟨⟨e₁.toFun x, U₁.2.1 ⟨x, rfl⟩⟩,
        show j.1 _ ∈ (V.1 : Set Y₂.M) from (hj x).symm ▸ V.2.1 ⟨x, rfl⟩, rfl⟩,
      by rintro _ ⟨u, -, rfl⟩; exact U₁.2.2 u.2⟩
  have memU : ∀ V (p : Y₁.M), p ∈ ((W V).1 : Set Y₁.M) → p ∈ (U₁.1 : Set Y₁.M) := by
    rintro V _ ⟨u, -, rfl⟩; exact u.2
  have memV : ∀ V (p : Y₁.M) (hp : p ∈ ((W V).1 : Set Y₁.M)),
      j.1 ⟨p, memU V p hp⟩ ∈ (V.1 : Set Y₂.M) := by
    rintro V _ ⟨u, hu, rfl⟩; exact hu
  have hWU : ∀ V, (W V).1 ≤ U₁.1 := fun V p hp => memU V p hp
  have hWmono : ∀ {V V' : e₂.NbhdIndex}, V ≤ V' → W V ≤ W V' := by
    rintro V V' hV _ ⟨u, hu, rfl⟩
    exact ⟨u, (show (V.1 : Set Y₂.M) ⊆ V'.1 from hV) hu, rfl⟩
  let g : ∀ V, Y₁.ofOpens (W V).1 ⟶ Y₂.ofOpens V.1 := fun V =>
    ⟨fun p => ⟨j.1 ⟨p.1, memU V p.1 p.2⟩, memV V p.1 p.2⟩,
      (ContMDiff.subtypeVal_comp_iff (I := Y₁.I) (I' := Y₂.I) V.1 _).mp
        (j.2.comp (contMDiff_inclusion (I := Y₁.I) (hWU V)))⟩
  let c : Cocone (e₂.nbhd.diagram.op ⋙ coyoneda) :=
    { pt := e₁.nbhd.copresheaf
      ι := { app := fun V => coyoneda.map (g V.unop).op ≫
                colimit.ι (e₁.nbhd.diagram.op ⋙ coyoneda) (op (W V.unop))
             naturality := fun V V' f => by
              have hw := colimit.w (e₁.nbhd.diagram.op ⋙ coyoneda)
                (homOfLE (hWmono (leOfHom f.unop))).op
              refine Eq.trans ?_ ((congrArg (fun k => coyoneda.map (g V.unop).op ≫ k) hw).trans
                (Category.comp_id _).symm)
              rfl } }
  refine ⟨⟨(colimit.desc (e₂.nbhd.diagram.op ⋙ coyoneda) c).op⟩, ?_, ?_⟩
  · apply InducedCategory.hom_ext
    apply Quiver.Hom.unop_inj
    apply colimit.hom_ext
    intro V
    have hc : e₁.corestrict (W V.unop) ≫ g V.unop = e₂.corestrict V.unop :=
      Subtype.ext (funext fun x => Subtype.ext (hj x))
    erw [colimit.ι_desc_assoc, colimit.ι_desc]
    dsimp only [Quiver.Hom.unop_op]
    erw [Category.assoc, colimit.ι_desc, ← Category.assoc, ← Functor.map_comp, ← op_comp, hc]
  · have h : colimit.ι (e₂.nbhd.diagram.op ⋙ coyoneda) (op e₂.interiorNbhd) ≫
        colimit.desc (e₂.nbhd.diagram.op ⋙ coyoneda) c =
        coyoneda.map (g e₂.interiorNbhd).op ≫
          colimit.ι (e₁.nbhd.diagram.op ⋙ coyoneda) (op (W e₂.interiorNbhd)) :=
      colimit.ι_desc c (op e₂.interiorNbhd)
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app h Y₂)
      (Y₂.inclusion e₂.interiorNbhd.1)
    have h2 : g e₂.interiorNbhd ≫ Y₂.inclusion e₂.interiorNbhd.1 =
        e₁.nbhdDiagram.map (homOfLE (hWU e₂.interiorNbhd)) ≫ j := rfl
    refine Eq.trans h1 (Eq.trans ?_ (e₁.germ_map_comp (homOfLE (hWU e₂.interiorNbhd)) j))
    exact congrArg (e₁.germ (W e₂.interiorNbhd)) h2

/-- A map between the pro-manifolds of neighbourhoods is determined by a smooth map that induces
it. -/
theorem IsInducedBy.hom_ext {Y Y' : SmoothManifoldCat} {e : X.InteriorEmbedding Y}
    {e' : X.InteriorEmbedding Y'} {ψ ψ' : e.nbhd ⟶ e'.nbhd} {U : e.NbhdIndex}
    {g : Y.ofOpens U.1 ⟶ Y'} (h : e.IsInducedBy e' ψ U g) (h' : e.IsInducedBy e' ψ' U g) :
    ψ = ψ' := by
  apply InducedCategory.hom_ext
  apply Quiver.Hom.unop_inj
  ext Z s
  obtain ⟨V', f, rfl⟩ := e'.exists_germ_eq s
  obtain ⟨W, hWU, k, hk, happ⟩ := h.exists_app_germ V'
  obtain ⟨W', hW'U, k', hk', happ'⟩ := h'.exists_app_germ V'
  refine (happ f).trans (Eq.trans ?_ (happ' f).symm)
  let W'' : e.NbhdIndex := ⟨W.1 ⊓ W'.1, Set.subset_inter W.2.1 W'.2.1, fun _ hq => W.2.2 hq.1⟩
  refine (e.germ_eq_germ_iff _ _).2 ⟨W'',
    homOfLE (show W'' ≤ W from (inf_le_left : W.1 ⊓ W'.1 ≤ W.1)),
    homOfLE (show W'' ≤ W' from (inf_le_right : W.1 ⊓ W'.1 ≤ W'.1)),
    Subtype.ext (funext fun q => ?_)⟩
  exact congrArg f.1 (Subtype.ext ((hk ⟨q.1, q.2.1⟩).trans (hk' ⟨q.1, q.2.2⟩).symm))

end SmoothManifoldCat.InteriorEmbedding

end
