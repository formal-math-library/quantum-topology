import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.CatC.Nerve
import Canon.TensorCat.TC.Presentation

/-!
# The arrows of the space of a simplicial category

The space of a simplicial category whose category of points is discrete has as its spaces of arrows
the nerves of the categories of strings of length one with given ends. The nerves of the strings of
length two with given vertices map to its spaces of composition witnesses.

## Main results

* `FurtherProofs.CatC.trianglesMap_compFirst`, `trianglesMap_compSecond`,
  `trianglesMap_compComposite`: the edges of a triangle with given vertices.
* `FurtherProofs.CatC.isIso_edgesMap`: strings with given ends are the spaces of arrows.
-/

open CategoryTheory HigherCat Simplicial Opposite BraidedDualizability.BrTensModel.Universe
  HigherCat.NUpleSimplicialSpace MonoidalCategory CartesianMonoidalCategory

universe w

noncomputable section

namespace FurtherProofs.CatC

section Levelwise

variable {J : Type*} [Category J] {W W' F G H F' G' H' : J ⥤ SSet.{w}}

/-- Comparison maps of squares and maps of cospans. -/
theorem lift_hoPullbackFunctor_map {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}
    {p : W ⟶ F} {q : W ⟶ G} (h : p ≫ f = q ≫ g) (a : F ⟶ F') (b : G ⟶ G') (c : H ⟶ H')
    (h₁ : f ≫ c = a ≫ f') (h₂ : g ≫ c = b ≫ g') (ψ : W ⟶ W') {p' : W' ⟶ F'} {q' : W' ⟶ G'}
    (h' : p' ≫ f' = q' ≫ g') (hp : p ≫ a = ψ ≫ p') (hq : q ≫ b = ψ ≫ q') :
    hoPullbackFunctor.lift h ≫ hoPullbackFunctor.map a b c h₁ h₂ =
      ψ ≫ hoPullbackFunctor.lift h' := by
  ext j : 2
  dsimp only [NatTrans.comp_app, hoPullbackFunctor.lift, hoPullbackFunctor.map]
  erw [hoPullback.lift_map, hoPullback.comp_lift]
  exact hoPullback.lift_congr _ (congrArg (fun φ => NatTrans.app φ j) hp)
    (congrArg (fun φ => NatTrans.app φ j) hq)

theorem lift_app_fst {f : F ⟶ H} {g : G ⟶ H} {p : W ⟶ F} {q : W ⟶ G} (h : p ≫ f = q ≫ g) (j : J) :
    (hoPullbackFunctor.lift h).app j ≫ hoPullback.fst _ _ = p.app j :=
  hoPullback.lift_fst (by rw [← NatTrans.comp_app, h, NatTrans.comp_app])

theorem toPoint_ext (φ ψ : W ⟶ (Functor.const J).obj (Δ[0] : SSet.{w})) : φ = ψ :=
  NatTrans.ext (funext fun _ => SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The comparison map of a fibre over a base with only constant paths is an isomorphism. -/
theorem isIso_lift_of_fibre {f : F ⟶ H} {g : (Functor.const J).obj Δ[0] ⟶ H} {p : W ⟶ F}
    {q : W ⟶ (Functor.const J).obj Δ[0]} (h : p ≫ f = q ≫ g)
    (hH : ∀ j, HasConstantPaths (H.obj j))
    (hp : ∀ j l, Function.Injective ((p.app j).app l))
    (hf : ∀ j l x y, (f.app j).app l x = (g.app j).app l y → ∃ t, (p.app j).app l t = x) :
    IsIso (hoPullbackFunctor.lift h) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun j => isIso_hoPullback_lift_of_isPullback (hH j) (isPullback_of_forall_app
    (by rw [← NatTrans.comp_app, h, NatTrans.comp_app]) (fun l s t hst _ => hp j l hst)
    fun l x y hxy => (hf j l x y hxy).imp fun t ht => ⟨ht, point_obj_ext _ _⟩)

end Levelwise

/-- The nerve of a discrete category has only constant paths. -/
theorem hasConstantPaths_nerve {D : Type w} [Category.{w} D] [Quiver.IsThin D]
    (hD : ∀ x y : D, (x ⟶ y) → x = y) : HasConstantPaths (nerve D) := by
  have h {n : ℕ} (s : ComposableArrows D n) (i : Fin (n + 1)) : s.obj i = s.obj 0 :=
    (hD _ _ (s.map (homOfLE (Fin.zero_le i)))).symm
  let m : nerve D ⟶ discrete.obj D :=
    { app := fun j => ↾fun s : ComposableArrows D j.unop.len => s.obj 0
      naturality := fun j j' f => by
        ext s
        exact h (n := j.unop.len) s _ }
  have : ∀ j, Mono (m.app j) := fun j => (mono_iff_injective _).2 fun s t hst => by
    exact CategoryTheory.Functor.ext (fun i => (h _ i).trans (hst.trans (h _ i).symm))
      fun _ _ _ => Subsingleton.elim _ _
  have := NatTrans.mono_of_mono_app m
  exact HasConstantPaths.of_mono m (hasConstantPaths_discrete D)

/-- Functors to the chains in a category whose values have a property. -/
theorem exists_comp_core_eq {A J : Type*} [Category* A] [Category* J] (P : ObjectProperty A) {n : ℕ}
    (s : J ⥤ Core (ComposableArrows A n)) (h : ∀ j i, P ((s.obj j).of.obj i)) :
    ∃ t : J ⥤ Core (ComposableArrows P.FullSubcategory n),
      t ⋙ (P.ι.mapComposableArrows n).core = s := by
  have hP := (P.fullyFaithfulι).whiskeringRight (Fin (n + 1))
  refine ⟨{ obj := fun j => ⟨P.lift (s.obj j).of (h j)⟩
            map := fun {i j} f => ⟨hP.preimageIso (s.map f).iso⟩
            map_id := fun j => ?_
            map_comp := fun {i j l} f g => ?_ }, ?_⟩
  · refine Core.hom_ext (hP.map_injective ((hP.map_preimage _).trans ?_))
    rw [s.map_id]
    rfl
  · refine Core.hom_ext (hP.map_injective ((hP.map_preimage _).trans ?_))
    rw [s.map_comp]
    exact (congrArg₂ (· ≫ ·)
      (hP.map_preimage (X := P.lift _ (h i)) (Y := P.lift _ (h j)) (s.map f).iso.hom)
      (hP.map_preimage (X := P.lift _ (h j)) (Y := P.lift _ (h l)) (s.map g).iso.hom)).symm
  · refine CategoryTheory.Functor.ext (fun j => rfl) fun i j f => ?_
    change _ = 𝟙 _ ≫ s.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact Core.hom_ext (hP.map_preimage _)

/-- Functors that agree after a faithful functor that is injective on objects are equal. -/
theorem eq_of_comp_eq {A B J : Type*} [Category* A] [Category* B] [Category* J] {F : A ⥤ B}
    [F.Faithful] (hF : Function.Injective F.obj) {s t : J ⥤ A} (h : s ⋙ F = t ⋙ F) : s = t := by
  refine CategoryTheory.Functor.ext (fun j => hF (Functor.congr_obj h j))
    fun i j f => F.map_injective ?_
  rw [F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
  exact Functor.congr_hom h f

/-- Functors to the chains in a full subcategory are known in the category. -/
theorem comp_core_injective {A J : Type*} [Category* A] [Category* J] (P : ObjectProperty A) {n : ℕ}
    {s t : J ⥤ Core (ComposableArrows P.FullSubcategory n)}
    (h : s ⋙ (P.ι.mapComposableArrows n).core = t ⋙ (P.ι.mapComposableArrows n).core) : s = t := by
  have : (P.ι.mapComposableArrows n).Faithful :=
    inferInstanceAs ((Functor.whiskeringRight (Fin (n + 1)) P.FullSubcategory A).obj P.ι).Faithful
  have : (P.ι.mapComposableArrows n).core.Faithful :=
    ⟨fun h => Core.hom_ext ((P.ι.mapComposableArrows n).map_injective
      (congrArg (fun e => e.iso.hom) h))⟩
  refine eq_of_comp_eq (fun a b hab => congrArg Core.mk (eq_of_comp_eq (F := P.ι) ?_
    (congrArg Core.of hab))) h
  exact fun a b h => ObjectProperty.FullSubcategory.ext h

variable {C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}}

theorem stringsIncl_map {a b : ℕ} (f : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌)
    {v : Fin (b + 1) → C.obj (op ⦋0⦌)} {v' : Fin (a + 1) → C.obj (op ⦋0⦌)}
    (h : ∀ i, v (f.toOrderHom i) = v' i) :
    (chainNerve.map (stringsIncl v) ≫ (levelIso C (op ⦋b⦌)).hom) ≫
        (columnNerve.obj C).curry.map f.op =
      chainNerve.map (stringsMap f h).toCatHom ≫
        chainNerve.map (stringsIncl v') ≫ (levelIso C (op ⦋a⦌)).hom := by
  rw [Category.assoc, levelIso_naturality]
  rfl

/-- Strings with given vertices are the fibres of the vertices. -/
theorem exists_stringsIncl_eq {n : ℕ} (v : Fin (n + 1) → C.obj (op ⦋0⦌))
    {K : (Fin 1 → SimplexCategory)ᵒᵖ} {j : SimplexCategoryᵒᵖ}
    (x : (((columnNerve.obj C).curry _⦋n⦌).obj K).obj j) (y : (Δ[0] : SSet.{w}).obj j)
    (h : ∀ i : Fin (n + 1), (((columnNerve.obj C).curry.map
      (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op).app K).app j x =
        (((columnNerve.obj C).objPoint (point C (v i))).app K).app j y) :
    ∃ t : ((chainNerve.obj (Cat.of (Strings v))).obj K).obj j,
      ((chainNerve.map (stringsIncl v) ≫ (levelIso C (op ⦋n⦌)).hom).app K).app j t = x := by
  have h₀ (f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌) (x : C.obj (op ⦋0⦌)) :
      (C.map f.op).toFunctor.obj x = x := by
    rw [show f.op = 𝟙 _ from congrArg Quiver.Hom.op (Subsingleton.elim f (𝟙 _)), C.map_id]
    rfl
  obtain ⟨t, ht⟩ := exists_comp_core_eq (J := Fin (j.unop.len + 1)) (n := (K.unop 0).len)
    (fun s : C.obj (op ⦋n⦌) => ∀ i : Fin (n + 1), (stringVertex C (a := ⦋n⦌) i).obj s = v i)
    (show ComposableArrows (Core (ComposableArrows (C.obj (op ⦋n⦌)) (K.unop 0).len)) j.unop.len
      from x) (fun a b i => by
        have := congrArg (fun z : ComposableArrows (Core (ComposableArrows (C.obj (op ⦋0⦌))
          (K.unop 0).len)) j.unop.len => (z.obj a).of.obj b) (h i)
        exact this.trans (h₀ _ _))
  exact ⟨t, ht⟩

theorem stringsIncl_injective {n : ℕ} (v : Fin (n + 1) → C.obj (op ⦋0⦌))
    {K : (Fin 1 → SimplexCategory)ᵒᵖ} {j : SimplexCategoryᵒᵖ} :
    Function.Injective (((chainNerve.map (stringsIncl v) ≫
      (levelIso C (op ⦋n⦌)).hom).app K).app j) := fun _ _ h =>
  comp_core_injective (J := Fin (j.unop.len + 1)) (n := (K.unop 0).len)
    (fun s : C.obj (op ⦋n⦌) => ∀ i : Fin (n + 1), (stringVertex C (a := ⦋n⦌) i).obj s = v i) h

variable [Quiver.IsThin (C.obj (op ⦋0⦌))]

/-- A discrete category of points has only constant paths. -/
theorem hasConstantPaths_points (hd : ∀ x y : C.obj (op ⦋0⦌), (x ⟶ y) → x = y)
    (K : (Fin 1 → SimplexCategory)ᵒᵖ) :
    HasConstantPaths (((columnNerve.obj C).curry _⦋0⦌).obj K) := by
  have (n : ℕ) : Quiver.IsThin (Core (ComposableArrows (C.obj (op ⦋0⦌)) n)) := fun a b =>
    ⟨fun f g => Core.hom_ext (NatTrans.ext (funext fun _ => Subsingleton.elim _ _))⟩
  exact hasConstantPaths_nerve (D := Core (ComposableArrows (C.obj (op ⦋0⦌)) (K.unop 0).len))
    fun a b f => congrArg Core.mk (CategoryTheory.Functor.ext (fun i => hd _ _ (f.iso.hom.app i))
      fun _ _ _ => Subsingleton.elim _ _)

theorem trianglesMap_compFirst (x y z : C.obj (op ⦋0⦌)) :
    trianglesMap x y z ≫ (columnNerve.obj C).compFirst _ _ _ =
      chainNerve.map (firstEdge x y z).toCatHom ≫ edgesMap x y :=
  lift_hoPullbackFunctor_map _ _ _ _ _ _ _ _ (stringsIncl_map (SimplexCategory.δ 2) _)
    (toPoint_ext _ _)

theorem trianglesMap_compSecond (x y z : C.obj (op ⦋0⦌)) :
    trianglesMap x y z ≫ (columnNerve.obj C).compSecond _ _ _ =
      chainNerve.map (secondEdge x y z).toCatHom ≫ edgesMap y z :=
  lift_hoPullbackFunctor_map _ _ _ _ _ _ _ _ (stringsIncl_map (SimplexCategory.δ 0) _)
    (toPoint_ext _ _)

theorem trianglesMap_compComposite (x y z : C.obj (op ⦋0⦌)) :
    trianglesMap x y z ≫ (columnNerve.obj C).compComposite _ _ _ =
      chainNerve.map (longEdge x y z).toCatHom ≫ edgesMap x z :=
  lift_hoPullbackFunctor_map _ _ _ _ _ _ _ _ (stringsIncl_map (SimplexCategory.δ 1) _)
    (toPoint_ext _ _)

theorem edgesMap_homSpaceArrow (x y : C.obj (op ⦋0⦌)) :
    edgesMap x y ≫ TensorCat.TCPresentation.homSpaceArrow (columnNerve.obj C) _ _ =
      chainNerve.map (stringsIncl ![x, y]) ≫ (levelIso C (op ⦋1⦌)).hom := by
  ext K : 2
  exact lift_app_fst _ K

/-- Over a discrete category of points the edges with given ends are the space of arrows. -/
theorem isIso_edgesMap (hd : ∀ x y : C.obj (op ⦋0⦌), (x ⟶ y) → x = y) (x y : C.obj (op ⦋0⦌)) :
    IsIso (edgesMap x y) := by
  refine isIso_lift_of_fibre _
    (fun K => (hasConstantPaths_points hd K).tensor (hasConstantPaths_points hd K))
    (fun _ _ => stringsIncl_injective ![x, y]) fun K j s t h => exists_stringsIncl_eq ![x, y] s t
      (Fin.forall_fin_two.2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)

end FurtherProofs.CatC
