/-
Maps between edges of right exact displayed functors.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Columns
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.EquivFib
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.MapEdgeRex
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Move
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexEdges
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.RexSegal

/-!
# Maps between edges of right exact displayed functors

Maps between edges over `⟨1⟩` are known on the morphisms along the edge over the identity, and an
edge moves objects by its displayed functor.

## Main definitions

* `FurtherProofs.CatC.Displayed.edgePush F r`: the functor `F` moves the objects of its edge.

## Main results

* `FurtherProofs.CatC.Displayed.IsRexEdge.map_ext`
* `FurtherProofs.CatC.Displayed.nonempty_pushFunctor_iso`
-/

open CategoryTheory CategoryTheory.Limits HigherCat

namespace FurtherProofs.CatC.Displayed

/-- Maps between edges over `⟨1⟩` are equal if they are on the morphisms along the edge. -/
theorem IsRexEdge.map_ext {W W' : Displayed (1 : ℕ) (Fin 2)} (hW : W.IsRexEdge)
    (hW' : W'.IsRexEdge) {T T' : W ⟶ W'} (hT : IsVertical T) (hT' : IsVertical T')
    (h : ∀ {x : W.Ob 0 (𝟙 _)} {y : W.Ob 1 (𝟙 _)} (a : W.Hom (Fin.zero_le 1) (𝟙 _) x y),
      HEq (T.map a) (T'.map a)) : T = T' := by
  obtain ⟨F, hF, e, he⟩ := hW.exists_mapEdge (V := (vertex 0).obj W) (V' := (vertex 1).obj W)
    rfl rfl
  obtain ⟨F', hF', e', he'⟩ := hW'.exists_mapEdge (V := (vertex 0).obj W) (V' := (vertex 1).obj W)
    (hT 0).choose.symm (hT 1).choose.symm
  obtain ⟨t, ht, -⟩ := existsUnique_transMap (he.comp (hT.comp he'.inv))
  obtain ⟨t', ht', -⟩ := existsUnique_transMap (he.comp (hT'.comp he'.inv))
  have key : t = t' := by
    refine IsRexFamily.hom_ext (hW.isRexFamily 0) (hW.isRexFamily 1) (F := ⟨F', hF'⟩)
      (G := ⟨F, hF⟩) fun j => ?_
    obtain rfl := Subsingleton.elim j 0
    suffices hr : ∀ r, r = 𝟙 _ → ∀ x : ((vertex 0).obj W).Ob 0 r, t.app x = t'.app x from
      hr _ (segalMorphism_one 0)
    rintro _ rfl x
    have hG {x x' : W'.Ob 0 (𝟙 _)} {y y' : W'.Ob 1 (𝟙 _)} (hx : x = x') (hy : y = y')
        {b : W'.Hom (Fin.zero_le 1) (𝟙 _) x y} {b' : W'.Hom (Fin.zero_le 1) (𝟙 _) x' y'}
        (hb : HEq b b') : HEq (e'.inv.map b) (e'.inv.map b') := by
      subst hx hy
      rw [eq_of_heq hb]
    have h₀ (t : Trans F' F) : (transMap t).map (i := 0) (j := 1) (h := Fin.zero_le 1) (r := 𝟙 _)
        (g := 𝟙 _) (x := x) (y := F.obj x) (((vertex 1).obj W).id (F.obj x)) = t.app x :=
      ((vertex 1).obj W).comp_id (t.app x)
    have h₁ {t : Trans F' F} {T : W ⟶ W'} (ht : transMap t = e.hom ≫ T ≫ e'.inv) :
        HEq (t.app x) (e'.inv.map (T.map (e.hom.map (i := 0) (j := 1) (h := Fin.zero_le 1)
          (r := 𝟙 _) (g := 𝟙 _) (x := x) (y := F.obj x) (((vertex 1).obj W).id (F.obj x))))) :=
      (heq_of_eq (h₀ t)).symm.trans (Map.map_heq ht (i := 0) (j := 1) (h' := Fin.zero_le 1)
        (r := 𝟙 _) (g := 𝟙 _) (x := x) (y := F.obj x) (((vertex 1).obj W).id (F.obj x)))
    refine eq_of_heq ((h₁ ht).trans (HEq.trans (hG ?_ ?_ (h _)) (h₁ ht').symm))
    · exact eq_of_heq ((hT.obj_heq _).trans (hT'.obj_heq _).symm)
    · exact eq_of_heq ((hT.obj_heq _).trans (hT'.obj_heq _).symm)
  have := ht.symm.trans ((congrArg transMap key).trans ht')
  exact (cancel_epi e.hom).1 ((cancel_mono e'.inv).1 (by simpa using this))

section

variable {m k : SegalGamma}

/-- The edge of a displayed functor moves objects by it. -/
def edgePush {V V' : Displayed m (Fin 1)} (F : Map V V') (r : m ⟶ k) :
    (mapEdge F).PushFunctor (Fin.zero_le 1) r (𝟙 k) where
  functor := F.fib 0 r
  arrow x := V'.id (F.obj x)
  isCocart x := fun {n} h' l' g' z => by
    match n with
    | 0 => exact absurd h' (by decide)
    | 1 => exact isCocart_id (W := V') (F.obj x) (le_refl 0) g' z
  naturality f := (V'.comp_id (F.map f)).trans (V'.id_comp (F.map f)).symm

/-- An edge moves objects by its displayed functor. -/
theorem nonempty_pushFunctor_iso {W : Displayed m (Fin 2)}
    {F : Map ((vertex 0).obj W) ((vertex 1).obj W)} {e : mapEdge F ≅ W} (he : IsVertical e.hom)
    {r : m ⟶ k} (π : W.PushFunctor (Fin.zero_le 1) r (𝟙 k)) :
    Nonempty (π.functor ≅ Map.fib F 0 r) := by
  obtain ⟨κ⟩ := π.nonempty_iso ((edgePush F r).ofIso e)
  obtain ⟨e₀, h₀⟩ := he.inv 0
  obtain ⟨e₁, h₁⟩ := he 1
  have h₂ : Map.fib e.inv 0 r = 𝟭 (W.Fib 0 r) :=
    congrArg (fun T : (vertex 0).obj W ⟶ (vertex 0).obj W => Map.fib T 0 r) h₀
  have h₃ : Map.fib e.hom 1 r = 𝟭 (W.Fib 1 r) :=
    congrArg (fun T : (vertex 1).obj W ⟶ (vertex 1).obj W => Map.fib T 0 r) h₁
  refine ⟨κ ≪≫ eqToIso ?_⟩
  exact congr (congrArg (fun S T => S ⋙ Map.fib F 0 r ⋙ T) h₂) h₃

end

end FurtherProofs.CatC.Displayed
