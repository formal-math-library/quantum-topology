/-
Families of edges of right exact functors come from an edge.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Columns
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexExtension
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexTransformations
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.TransEdge

/-!
# Families of edges of right exact functors

The edges of right exact functors over `⟨m⟩` between two families of linear categories are the
families of edges over `⟨1⟩`, and so are their maps.

## Main results

* `FurtherProofs.CatC.Displayed.IsRexFamily.exists_edge`
* `FurtherProofs.CatC.Displayed.IsRexEdge.existsUnique_map`
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

variable {m m' : SegalGamma} {P : Type} [Preorder P]

theorem segalMorphism_one (j : Fin 1) : SegalGamma.segalMorphism 1 j = 𝟙 _ := by
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun i : Fin 2 => ?_))
  obtain rfl := Subsingleton.elim j 0
  fin_cases i <;> rfl

/-- Transformations between right exact functors over `⟨1⟩` are given over the identity. -/
theorem IsRexFamily.existsUnique_trans_one {V V' : Displayed (1 : ℕ) (Fin 1)} (hV : V.IsRexFamily)
    (hV' : V'.IsRexFamily) {F G : Map V V'} (hF : IsRexMap F) (hG : IsRexMap G)
    (τ : F.fib 0 (𝟙 _) ⟶ G.fib 0 (𝟙 _)) :
    ∃! t : Trans F G, ∀ x : V.Fib 0 (𝟙 _), t.app x = τ.app x := by
  have key : ∀ σ : Fin 1 → @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ),
      σ = SegalGamma.segalMorphism 1 → ∀ τ : ∀ j, F.fib 0 (σ j) ⟶ G.fib 0 (σ j),
        ∃! t : Trans F G, ∀ j (x : V.Fib 0 (σ j)), t.app x = (τ j).app x := by
    rintro _ rfl τ
    exact hV.existsUnique_trans hV' hF hG τ
  have h := key (fun _ => 𝟙 _) (funext fun j => (segalMorphism_one j).symm) fun _ => τ
  simpa using h

/-- Families of edges come from an edge. -/
theorem IsRexFamily.exists_edge {V V' : Displayed m (Fin 1)} (hV : V.IsRexFamily)
    (hV' : V'.IsRexFamily) {H : Fin m → Displayed (1 : ℕ) (Fin 2)} (hH : ∀ j, (H j).IsRexEdge)
    (h₀ : ∀ j, (vertex 0).obj (H j) = V.restrict (SegalGamma.segalMorphism m j) OrderHom.id)
    (h₁ : ∀ j, (vertex 1).obj (H j) = V'.restrict (SegalGamma.segalMorphism m j) OrderHom.id) :
    ∃ W : Displayed m (Fin 2), W.IsRexEdge ∧ (vertex 0).obj W = V ∧ (vertex 1).obj W = V' ∧
      ∀ j, ∃ e : W.restrict (SegalGamma.segalMorphism m j) OrderHom.id ≅ H j, IsVertical e.hom := by
  choose F hF e he using fun j => (hH j).exists_mapEdge (h₀ j) (h₁ j)
  obtain ⟨G, hG, hGF⟩ := hV.exists_map hV' (fun j => (F j).fib 0 (𝟙 _))
    (fun j => (hF j).preservesFiniteColimits 0 (𝟙 _))
    (fun j x z => (hF j).map_scal (i := 0) (r := 𝟙 _) x z)
  refine ⟨mapEdge G, isRexEdge_mapEdge hV hV' hG, vertex_zero_mapEdge G, vertex_one_mapEdge G,
    fun j => ?_⟩
  obtain ⟨φ⟩ := hGF j
  let p := SegalGamma.segalMorphism m j
  let G' : Map (V.restrict p OrderHom.id) (V'.restrict p OrderHom.id) :=
    (restrictFunctor p OrderHom.id).map G
  have hG' : IsRexMap G' := hG.restrict p
  obtain ⟨t, ht, -⟩ := (hV.restrict p).existsUnique_trans_one (hV'.restrict p) hG' (hF j) φ.hom
  obtain ⟨t', ht', -⟩ := (hV.restrict p).existsUnique_trans_one (hV'.restrict p) (hF j) hG' φ.inv
  have h : t.comp t' = Trans.id G' := by
    refine ((hV.restrict p).existsUnique_trans_one (hV'.restrict p) hG' hG' (𝟙 _)).unique ?_ ?_
    · intro x
      exact (comp_congr (ht x) (t'.app x)).trans ((congrArg (_ ≫ ·) (ht' x)).trans
        (φ.hom_inv_id_app x))
    · exact fun x => rfl
  have h' : t'.comp t = Trans.id (F j) := by
    refine ((hV.restrict p).existsUnique_trans_one (hV'.restrict p) (hF j) (hF j)
      (𝟙 _)).unique ?_ ?_
    · intro x
      exact (comp_congr (ht' x) (t.app x)).trans ((congrArg (_ ≫ ·) (ht x)).trans
        (φ.inv_hom_id_app x))
    · exact fun x => rfl
  let i : mapEdge G' ≅ mapEdge (F j) :=
    ⟨transMap t', transMap t, (transMap_comp t t').symm.trans ((congrArg transMap h).trans
      (transMap_id G')), (transMap_comp t' t).symm.trans ((congrArg transMap h').trans
        (transMap_id (F j)))⟩
  exact ⟨(asIso (edgeRestrict G p)).symm ≪≫ i ≪≫ e j,
    (IsVertical.inv (e := asIso (edgeRestrict G p)) (isVertical_edgeRestrict G p)).comp
      ((isVertical_transMap t').comp (he j))⟩

theorem inv_comp_eq_iff {C : Type*} [Category* C] {A B A₁ B₁ A₂ B₂ : C} (a : A₁ ≅ A) (b : B₁ ≅ B)
    (e : A₂ ≅ A₁) (e' : B₂ ≅ B₁) {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂} (t : A ⟶ B)
    (h : e.hom ≫ f = g ≫ e'.hom) :
    a.inv ≫ f ≫ b.hom = t ↔ g = e.hom ≫ a.hom ≫ t ≫ b.inv ≫ e'.inv := by
  obtain rfl : g = e.hom ≫ f ≫ e'.inv := by
    rw [← Category.assoc, h]
    simp
  rw [cancel_epi, ← Category.assoc, ← Category.assoc, ← Category.assoc, cancel_mono,
    Category.assoc, Iso.inv_comp_eq, ← Iso.eq_comp_inv]

/-- Families of maps of edges come from a unique one. -/
theorem IsRexEdge.existsUnique_map {W W' : Displayed m (Fin 2)} (hW : W.IsRexEdge)
    (hW' : W'.IsRexEdge) (h : ∀ i, (vertex i).obj W = (vertex i).obj W')
    {T : ∀ j : Fin m, (restrictFunctor (SegalGamma.segalMorphism m j) OrderHom.id).obj W ⟶
      (restrictFunctor (SegalGamma.segalMorphism m j) OrderHom.id).obj W'}
    (hT : ∀ j, IsVertical (T j)) :
    ∃! S : W ⟶ W', IsVertical S ∧
      ∀ j, (restrictFunctor (SegalGamma.segalMorphism m j) OrderHom.id).map S = T j := by
  obtain ⟨F, hF, e, he⟩ := hW.exists_mapEdge (h 0) (h 1)
  obtain ⟨F', hF', e', he'⟩ := hW'.exists_mapEdge rfl rfl
  have hV := hW'.isRexFamily 0
  have hV' := hW'.isRexFamily 1
  let p := SegalGamma.segalMorphism m
  let ρ (j : Fin m) := restrictFunctor (P := Fin 2) (p j) OrderHom.id
  let S (j : Fin m) : mapEdge ((restrictFunctor (p j) OrderHom.id).map F) ⟶
      mapEdge ((restrictFunctor (p j) OrderHom.id).map F') :=
    edgeRestrict F (p j) ≫ (ρ j).map e.hom ≫ T j ≫ (ρ j).map e'.inv ≫
      (edgeRestrictIso F' (p j)).inv
  have hS (j : Fin m) : IsVertical (S j) :=
    (isVertical_edgeRestrict F (p j)).comp ((he.restrict (p j) OrderHom.id).comp ((hT j).comp
      ((he'.inv.restrict (p j) OrderHom.id).comp
        (IsVertical.inv (e := edgeRestrictIso F' (p j)) (isVertical_edgeRestrict F' (p j))))))
  choose θ hθ using fun j => (existsUnique_transMap (hS j)).exists
  obtain ⟨t, ht, ht'⟩ := hV.existsUnique_trans hV' hF' hF fun j => (θ j).fib 0 (𝟙 _)
  have key (t : Trans F' F) (j : Fin m) : (ρ j).map (e.inv ≫ transMap t ≫ e'.hom) = T j ↔
      t.restrict (p j) = θ j := by
    rw [← transMap_injective.eq_iff, hθ j, Functor.map_comp, Functor.map_comp]
    exact inv_comp_eq_iff ((ρ j).mapIso e) ((ρ j).mapIso e') (edgeRestrictIso F (p j))
      (edgeRestrictIso F' (p j)) (T j) (edgeRestrict_naturality t (p j))
  refine ⟨e.inv ≫ transMap t ≫ e'.hom, ⟨he.inv.comp ((isVertical_transMap t).comp he'),
    fun j => (key t j).2 ?_⟩, ?_⟩
  · exact ((hV.restrict (p j)).existsUnique_trans_one (hV'.restrict (p j)) (hF'.restrict (p j))
      (hF.restrict (p j)) ((θ j).fib 0 (𝟙 _))).unique (fun x => ht j x) fun _ => rfl
  · rintro S₂ ⟨h₂, h₂'⟩
    obtain ⟨t₂, ht₂, -⟩ := existsUnique_transMap (he.comp (h₂.comp he'.inv))
    obtain rfl : S₂ = e.inv ≫ transMap t₂ ≫ e'.hom := by simp [ht₂]
    rw [ht' t₂ fun j x => congrArg (fun t : Trans _ _ => t.app (i := 0) (r := 𝟙 _) x)
      ((key t₂ j).1 (h₂' j))]

end FurtherProofs.CatC.Displayed
