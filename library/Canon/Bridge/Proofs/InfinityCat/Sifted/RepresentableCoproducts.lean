import Canon.Bridge.Proofs.InfinityCat.Sifted.ClosedUnderSiftedColimits
import Canon.Bridge.Proofs.InfinityCat.Sifted.UniversalElementEdges
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.DiscreteColimitFamilies
import Canon.Lemmas.InfinityCat.FullSubcomplexFamilies
import Canon.Lemmas.InfinityCat.SpacesPointwiseProducts
import Canon.Lemmas.InfinityCat.UniversalArrowProducts

/-!
# Representables preserve finite coproducts in the sifted cocompletion

Let `i s : c s ⟶ a` exhibit `a` as a finite coproduct in `C`.  By the Yoneda lemma, families of
arrows from `j a` to a presheaf `X` are families of points of `X a`, and composition with `j (i s)`
becomes composition with `X (i s)`.  So if `X` turns the coproduct into a product, they are tuples
of families of arrows from the `j (c s)`.  Hence `j` preserves finite coproducts as a functor to the
sifted cocompletion, although not as a functor to all presheaves.

See more: Lurie, *Higher topos theory*, Proposition 5.5.8.10 (2).

## Main results

* `InfinityCat.preservesFiniteCoproducts_of_yoneda`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits Opposite SSet
open InfinityFoundations (IsYonedaEmbedding)
open InfinityCat.DiscreteDiagram (sset)

noncomputable section

namespace InfinityCat

/-- A constant family followed by a map is the constant family of the image. -/
theorem constEdge_comp {X Y : SSet.{u}} (M : SSet.{u}) {x z : X _⦋0⦌} (e : SSet.Edge x z)
    (F : X ⟶ Y) : constEdge M e ≫ F = constEdge M (e.map F) := by
  rw [constEdge, constEdge, Category.assoc, SSet.yonedaEquiv_symm_comp]
  rfl

variable {C : SSet.{w + 1}} [Quasicategory C]

/-- The value of a presheaf at an edge of `C`. -/
def presheafValueEdge {a c : C _⦋0⦌} (i : SSet.Edge c a) (X : (presheaves.{w} C) _⦋0⦌) :
    SSet.Edge ((evalAt kanComplexNerve.{w} (opObjEquiv.symm a)).app _ X)
      ((evalAt kanComplexNerve.{w} (opObjEquiv.symm c)).app _ X) :=
  MapEdge.component (evalAtEdge kanComplexNerve.{w} (oppositeEdge i))
    (ι₀_evalAtEdge _ _) (ι₁_evalAtEdge _ _) X

omit [Quasicategory C] in
/-- The value at an edge is the image of the edge. -/
theorem presheafValueEdge_edge {a c : C _⦋0⦌} (i : SSet.Edge c a) (X : (presheaves.{w} C) _⦋0⦌) :
    (presheafValueEdge i X).edge = (homOfVertex X).app _ (oppositeEdge i).edge :=
  component_evalAtEdge _ (oppositeEdge i) X

variable [Quasicategory kanComplexNerve.{w}] [Quasicategory (presheaves.{w} C)]

omit [Quasicategory C] in
/-- Through universal elements that agree along an edge, composition with the image of the edge
is composition with the value of the presheaf at it. -/
theorem edgeCls_imageCls_eq_comp_presheafValueEdge {j : C ⟶ presheaves.{w} C} {a c : C _⦋0⦌}
    (i : SSet.Edge c a)
    (ηa : SSet.Edge kanComplexNerve.point.{w}
      ((evalAt kanComplexNerve.{w} (opObjEquiv.symm a)).app _ (j.app _ a)))
    (ηc : SSet.Edge kanComplexNerve.point.{w}
      ((evalAt kanComplexNerve.{w} (opObjEquiv.symm c)).app _ (j.app _ c)))
    (hη : homotopyHom ηa ≫ homotopyHom (presheafValueEdge i (j.app _ a)) =
      homotopyHom ηc ≫
        homotopyHom ((i.map j).map (evalAt kanComplexNerve.{w} (opObjEquiv.symm c))))
    {X : (presheaves.{w} C) _⦋0⦌} {M : SSet.{w + 1}}
    {ψ : M ⟶ SSet.mapSpace (presheaves.{w} C) (j.app _ a) X}
    {χ : M ⟶ SSet.mapSpace (presheaves.{w} C) (j.app _ c) X}
    (h : constCls M (i.map j) ≫ MapSpace.cls ψ = MapSpace.cls χ) :
    edgeCls ηc M ≫ imageCls (evalAt kanComplexNerve.{w} (opObjEquiv.symm c)) χ =
      (edgeCls ηa M ≫ imageCls (evalAt kanComplexNerve.{w} (opObjEquiv.symm a)) ψ) ≫
        constCls M (presheafValueEdge i X) := by
  let E := evalAt kanComplexNerve.{w} (opObjEquiv.symm c)
  let F := evalAt kanComplexNerve.{w} (opObjEquiv.symm a)
  -- composition with the image of the edge
  have h₁ : constCls M ((i.map j).map E) ≫ imageCls E ψ = imageCls E χ :=
    MapEdge.cls_comp_cls_map h E (constEdge_comp M _ E) rfl rfl _ _ _ _ _ _
  -- agreement of the universal elements
  obtain ⟨d, hd⟩ := TwoCells.exists_homMk_eq
    (homotopyHom ηa ≫ homotopyHom (presheafValueEdge i (j.app _ a)))
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff _ _ d).2 hd.symm
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff ηc ((i.map j).map E) d).2
    (hη.symm.trans hd.symm)
  have h₂ : constCls M ηc ≫ constCls M ((i.map j).map E) =
      constCls M ηa ≫ constCls M (presheafValueEdge i (j.app _ a)) :=
    (constCls_comp t).trans (constCls_comp s).symm
  -- naturality of evaluation in the object
  have hθ : ∀ Y : (presheaves.{w} C) _⦋0⦌, (SSet.const Y ▷ Δ[1] : M ⊗ Δ[1] ⟶ _) ≫
      evalAtEdge kanComplexNerve.{w} (oppositeEdge i) =
      constEdge M (presheafValueEdge i Y) := fun Y => by
    refine Eq.trans ?_ (congrArg (snd M Δ[1] ≫ ·) (SSet.yonedaEquiv.symm_apply_apply _)).symm
    rw [← Category.assoc (snd M Δ[1])]
    refine congrArg (· ≫ evalAtEdge kanComplexNerve.{w} (oppositeEdge i)) ?_
    exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have h₃ : constCls M (presheafValueEdge i (j.app _ a)) ≫ imageCls E ψ =
      imageCls F ψ ≫ constCls M (presheafValueEdge i X) := by
    obtain ⟨e, e₀, e₁, he⟩ := MapEdge.exists_cls_eq
      (imageCls F ψ ≫ constCls M (presheafValueEdge i X))
    refine (Eq.trans ?_ he)
    have nat := MapEdge.cls_whisker_natural (evalAtEdge kanComplexNerve.{w} (oppositeEdge i))
      (ι₀_evalAtEdge _ _) (ι₁_evalAtEdge _ _) (MapSpace.family ψ) (MapSpace.ι₀_family ψ)
      (MapSpace.ι₁_family ψ)
    have e' := MapEdge.cls_comp_congr he.symm rfl (hθ X).symm rfl
      (f' := SSet.const (j.app _ a) ≫ F) (g' := SSet.const X ≫ F) (j' := SSet.const X ≫ E)
      (by rw [← Category.assoc, MapSpace.ι₀_family]) (by rw [← Category.assoc, MapSpace.ι₁_family])
      (by rw [SSet.ι₀_comp_assoc, ι₀_evalAtEdge]) (by rw [SSet.ι₁_comp_assoc, ι₁_evalAtEdge])
      (e₀.trans (const_comp _ _).symm) (e₁.trans (const_comp _ _).symm)
    exact MapEdge.cls_comp_congr (nat.symm.trans e') (hθ _) rfl rfl _ _ _ _ _ _
  calc edgeCls ηc M ≫ imageCls E χ
      = constCls M ηc ≫ constCls M ((i.map j).map E) ≫ imageCls E ψ := by rw [h₁]; rfl
    _ = constCls M ηa ≫ imageCls F ψ ≫ constCls M (presheafValueEdge i X) := by
        rw [← Category.assoc, h₂, Category.assoc, h₃]
    _ = _ := (Category.assoc _ _ _).symm

omit [Quasicategory (presheaves.{w} C)] in
/-- A presheaf that turns finite coproducts into products turns families of points of the vertex
of a finite coproduct into tuples of families of points of the summands. -/
theorem exists_unique_points_of_mem_siftedCocompletion {X : (presheaves.{w} C) _⦋0⦌}
    (hX : PreservesFiniteCoproducts (opFunctor.map (homOfVertex X)))
    {K : SSet.{w + 1}} [K.Finite] [K.HasDimensionLT 1] {k : K ⊗ Δ[1] ⟶ C} {a : C _⦋0⦌}
    (hk : IsColimitCocone k a) {I : Type (w + 1)} (e : sset I ≅ K) {c : I → C _⦋0⦌}
    (i : ∀ s, SSet.Edge (c s) a)
    (hc : ∀ s : (sset I) _⦋0⦌, (ι₀ ≫ e.hom ▷ Δ[1] ≫ k).app _ s = c s)
    (hi : ∀ s : (sset I) _⦋0⦌,
      (MapEdge.component (e.hom ▷ Δ[1] ≫ k) rfl rfl s).edge = (i s).edge)
    (M : SSet.{w + 1}) (v : ∀ s, M ⟶ SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point
      ((evalAt kanComplexNerve.{w} (opObjEquiv.symm (c s))).app _ X)) :
    ∃ v₀ : M ⟶ SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point
        ((evalAt kanComplexNerve.{w} (opObjEquiv.symm a)).app _ X),
      (∀ s, MapSpace.cls v₀ ≫ constCls M (presheafValueEdge (i s) X) = MapSpace.cls (v s)) ∧
      ∀ w, (∀ s, MapSpace.cls w ≫ constCls M (presheafValueEdge (i s) X) = MapSpace.cls (v s)) →
        MapSpace.cls w = MapSpace.cls v₀ := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory C.op.op := JoyalHorn.quasicategory_op
  have : Quasicategory kanComplexNerve.{w}.op := JoyalHorn.quasicategory_op
  let φ := (opFunctorCompOpFunctorIso.{w + 1}.app C).symm
  have hk' : IsColimitCocone (k ≫ φ.hom) (φ.hom.app _ a) := hk.comp_iso φ
  obtain ⟨d, hd, hda⟩ := exists_coconeCylinder_eq (k ≫ φ.hom) (φ.hom.app _ a) rfl hk'.1
  have hS := (mapsToColimit_iff_isColimitCocone _ d).1 (hX K _ d
    (IsColimitCocone.sset (by rwa [hd, hda])))
  rw [hd, hda] at hS
  let G : K ⊗ Δ[1] ⟶ kanComplexNerve.{w}.op := (k ≫ φ.hom) ≫ opFunctor.map (homOfVertex X)
  have hS' : IsColimitCocone (e.hom ▷ Δ[1] ≫ G)
      (opObjEquiv.symm ((evalAt kanComplexNerve.{w} (opObjEquiv.symm a)).app _ X)) := by
    rw [evalAt_app_eq_homOfVertex]
    exact isColimitCocone_iff_isColimitCylinder.2
      ((IsColimitCylinder.precomp_iff_rightAnodyne hS.1 e.hom (rightAnodyne.of_isIso _)).2
        (isColimitCocone_iff_isColimitCylinder.1 hS))
  refine exists_unique_family_of_op (fun s => presheafValueEdge (i s) X) hS'
    (fun s => ?_) (fun s => ?_) M v
  · rw [evalAt_app_eq_homOfVertex]
    exact congrArg (fun t : C _⦋0⦌ => opObjEquiv.symm ((homOfVertex X).app (op ⦋0⦌)
      (opObjEquiv.symm t))) (hc s)
  · refine Eq.trans ?_ (congrArg opObjEquiv.symm (presheafValueEdge_edge (i s) X)).symm
    exact congrArg (fun t : C _⦋1⦌ => opObjEquiv.symm ((homOfVertex X).app (op ⦋1⦌)
      (opObjEquiv.symm t))) (hi s)

omit [Quasicategory kanComplexNerve.{w}] in
/-- A Yoneda embedding preserves finite coproducts as a functor to the sifted cocompletion. -/
theorem preservesFiniteCoproducts_of_yoneda {C : SSet.{w + 1}} [Quasicategory C]
    (hC : ∀ n, Small.{w} (C.obj n)) {j : C ⟶ presheaves.{w} C} (hj : IsYonedaEmbedding j)
    {j' : C ⟶ (siftedCocompletion C : SSet.{w + 1})} (h : j' ≫ (siftedCocompletion C).ι = j) :
    PreservesFiniteCoproducts j' := by
  intro K _ _ p d hd
  have : Quasicategory kanComplexNerve.{w} := CoherentNerve.quasicategory_simplicialNerve
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory (presheaves.{w} C) := MapEdge.quasicategory_sHom
  have : Quasicategory (siftedCocompletion C : SSet.{w + 1}) :=
    inferInstanceAs (Quasicategory (fullSubcomplex _ _ : SSet.{w + 1}))
  have := hC
  obtain ⟨η, hu, hη⟩ := InfinityFoundations.exists_universalElements hj
  obtain ⟨n, ⟨e⟩⟩ := DiscreteDiagram.exists_iso_sset_fin K
  let I := ULift.{w + 1} (Fin n)
  let k := coconeCylinder d
  let a := coconeApex d
  have hk : IsColimitCocone k a := isColimitCocone_of_sset hd
  let c : I → C _⦋0⦌ := fun s => (ι₀ ≫ e.hom ▷ Δ[1] ≫ k).app (op ⦋0⦌) s
  have hy : ∀ s : (sset I) _⦋0⦌, (ι₁ ≫ e.hom ▷ Δ[1] ≫ k).app _ s = a := fun s => by
    rw [SSet.ι₁_comp_assoc, ι₁_coconeCylinder, comp_const, SSet.const_app_vertex]
  let i : ∀ s : I, SSet.Edge (c s) a := fun s =>
    (MapEdge.component (e.hom ▷ Δ[1] ≫ k) rfl rfl s).ofEq rfl (hy s)
  rw [mapsToColimit_iff_isColimitCocone, isColimitCocone_iff_isColimitCylinder,
    ← IsColimitCylinder.precomp_iff_rightAnodyne
      (by rw [← Category.assoc, ι₁_coconeCylinder, const_comp]) e.hom (rightAnodyne.of_isIso _),
    ← isColimitCocone_iff_isColimitCylinder, ← Category.assoc]
  refine DiscreteDiagram.isColimitCocone_of_existsUnique_family
    (x := fun s => j'.app _ (c s)) ?_ (fun s => (i s).map j') (fun s => rfl) (fun s => ?_)
    fun M z v => ?_
  · rw [← Category.assoc, SSet.ι₁_comp_assoc, ι₁_coconeCylinder, comp_const, const_comp]
  · exact congrArg (j'.app _) (show _ = (i s).edge from rfl)
  obtain ⟨X, hX⟩ := z
  let ι := (siftedCocompletion C).ι
  have hj' : ∀ x : C _⦋0⦌, (j'.app _ x).1 = j.app _ x := fun x =>
    congrArg (fun φ : C ⟶ _ => φ.app _ x) h
  -- families in the sifted cocompletion as ambient families
  have amb : ∀ (x : C _⦋0⦌)
      (ψ : M ⟶ SSet.mapSpace (siftedCocompletion C : SSet.{w + 1}) (j'.app _ x) ⟨X, hX⟩),
      ∃ Ψ : M ⟶ SSet.mapSpace (presheaves.{w} C) (j.app _ x) X,
        MapSpace.family Ψ = MapSpace.family ψ ≫ ι := fun x ψ =>
    MapSpace.exists_family_eq _
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι) (MapSpace.ι₀_family ψ)).trans
        ((const_comp _ _).trans (congrArg SSet.const (hj' x)))))
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ι) (MapSpace.ι₁_family ψ)).trans
        (const_comp _ _)))
  have amb' : ∀ (x : C _⦋0⦌) (Ψ : M ⟶ SSet.mapSpace (presheaves.{w} C) (j.app _ x) X),
      ∃ ψ : M ⟶ SSet.mapSpace (siftedCocompletion C : SSet.{w + 1}) (j'.app _ x) ⟨X, hX⟩,
        MapSpace.family ψ ≫ ι = MapSpace.family Ψ := fun x Ψ => by
    obtain ⟨Φ, hΦ⟩ := MapSpace.exists_family_eq (a := (j'.app _ x).1) (b := X) (MapSpace.family Ψ)
      ((MapSpace.ι₀_family Ψ).trans (congrArg SSet.const (hj' x).symm)) (MapSpace.ι₁_family Ψ)
    obtain ⟨ψ, hψ⟩ := exists_family_comp_ι (a := j'.app _ x) (b := ⟨X, hX⟩) Φ
    exact ⟨ψ, hψ.trans hΦ⟩
  have hedge : ∀ s, constEdge M ((i s).map j') ≫ ι = constEdge M ((i s).map j) := fun s => by
    rw [constEdge_comp]
    refine congrArg (fun t => snd M Δ[1] ≫ SSet.yonedaEquiv.symm t) ?_
    exact congrArg (fun φ : C ⟶ _ => φ.app _ (i s).edge) h
  have compat : ∀ (s : I) {ψ : M ⟶ SSet.mapSpace (presheaves.{w} C) (j.app _ a) X}
      {χ : M ⟶ SSet.mapSpace (presheaves.{w} C) (j.app _ (c s)) X},
      constCls M ((i s).map j) ≫ MapSpace.cls ψ = MapSpace.cls χ →
      edgeCls (η (c s)) M ≫ imageCls _ χ =
        (edgeCls (η a) M ≫ imageCls _ ψ) ≫ constCls M (presheafValueEdge (i s) X) :=
    fun s _ _ hψ => edgeCls_imageCls_eq_comp_presheafValueEdge (i s) _ _ (hη a (c s) (i s)) hψ
  have point : ∀ (x : C _⦋0⦌) (Ψ : M ⟶ SSet.mapSpace (presheaves.{w} C) (j.app _ x) X),
      ∃ t : M ⟶ SSet.mapSpace kanComplexNerve.{w} kanComplexNerve.point
        ((evalAt kanComplexNerve.{w} (opObjEquiv.symm x)).app _ X),
        edgeCls (η x) M ≫ imageCls _ Ψ = MapSpace.cls t := fun x Ψ => by
    obtain ⟨g, g₀, g₁, hg⟩ := MapEdge.exists_cls_eq (edgeCls (η x) M ≫ imageCls _ Ψ)
    obtain ⟨t, rfl⟩ := MapSpace.exists_family_eq g g₀ g₁
    exact ⟨t, hg.symm⟩
  choose V hV using fun s => amb (c s) (v s)
  choose W hW using fun s => point (c s) (V s)
  obtain ⟨t₀, ht₀, htu⟩ := exists_unique_points_of_mem_siftedCocompletion
    ((vertex_mem_fullSubcomplex_iff _).1 hX) hk e i (fun _ => rfl) (fun _ => rfl) M W
  obtain ⟨Ψ, hΨ⟩ := ((hu a).exists_transport M X).2 (MapSpace.cls t₀)
  obtain ⟨ψ, hψ⟩ := amb' a Ψ
  refine ⟨ψ, fun s => ?_, fun w hw => ?_⟩
  · obtain ⟨g, g₀, g₁, hg⟩ := MapEdge.exists_cls_eq
      (constCls M ((i s).map j) ≫ MapSpace.cls Ψ)
    obtain ⟨χ, rfl⟩ := MapSpace.exists_family_eq g g₀ g₁
    have hχ : MapSpace.cls χ = MapSpace.cls (V s) :=
      (((hu (c s)).exists_transport M X).1 χ (V s)).1
        ((compat s hg.symm).trans ((congrArg (· ≫ _) hΨ).trans ((ht₀ s).trans (hW s).symm)))
    exact MapEdge.cls_comp_cls_of_comp_ι _ _ _ _ _ _ (hedge s) hψ (hV s).symm _ _ _ _ _ _
      (hg.symm.trans hχ)
  · obtain ⟨Ω, hΩ⟩ := amb a w
    obtain ⟨t, ht⟩ := point a Ω
    have htt : MapSpace.cls t = MapSpace.cls t₀ := htu t fun s => by
      rw [← ht, ← hW s]
      exact (compat s (MapEdge.cls_comp_cls_map (hw s) ι (hedge s) hΩ.symm (hV s).symm
        _ _ _ _ _ _)).symm
    exact MapEdge.cls_eq_of_comp_ι _ _ _ _ hΩ.symm hψ _ _ _ _
      ((((hu a).exists_transport M X).1 Ω Ψ).1 (ht.trans (htt.trans hΨ.symm)))

end InfinityCat

end
