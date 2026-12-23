import Canon.Lemmas.ComplementaryLemmas.DiagramSheaf.Stalk
import Mathlib.CategoryTheory.Sites.Point.Skyscraper

/-!
# Skyscraper sheaves on a diagram of spaces

A point of one of the spaces of a diagram is a point of the site of all open subsets, so it has
skyscraper sheaves. They are in general not cartesian.

## Main results

* `ComplementaryLemmas.DiagramOpen.point`: the points of the site.
* `ComplementaryLemmas.DiagramSheaf.not_isZero_stalk_skyscraper`,
  `ComplementaryLemmas.DiagramSheaf.isZero_stalk_skyscraper`: stalks of skyscraper sheaves.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace
open TopCat.Sheaf.Microlocal (moduleStalk)

noncomputable section

namespace ComplementaryLemmas

variable {D : Type u} [SmallCategory D] {X : D ⥤ TopCat.{u}}

/-- The maps that carry a point of one of the spaces of a diagram into a given open subset. -/
def DiagramOpen.fiber {d : D} (x : X.obj d) : DiagramOpen X ⥤ Type u where
  obj V := {f : d ⟶ V.index // X.map f x ∈ V.opens}
  map g := ↾fun f => ⟨f.1 ≫ g.index, by rw [X.map_comp]; exact g.mapsTo f.2⟩
  map_id V := by ext f; exact Category.comp_id _
  map_comp g h := by ext f; exact (Category.assoc _ _ _).symm

/-- A point of one of the spaces of a diagram, as a point of the site of all open subsets. -/
def DiagramOpen.point {d : D} (x : X.obj d) : (grothendieckTopology X).Point where
  fiber := fiber x
  isCofiltered :=
    { nonempty := ⟨⟨⟨d, ⊤⟩, ⟨𝟙 d, trivial⟩⟩⟩
      cone_objs := fun ⟨V, f⟩ ⟨W, g⟩ =>
        ⟨⟨⟨d, (Opens.map (X.map f.1)).obj V.opens ⊓ (Opens.map (X.map g.1)).obj W.opens⟩,
          ⟨𝟙 d, by rw [X.map_id]; exact ⟨f.2, g.2⟩⟩⟩,
          ⟨⟨f.1, inf_le_left⟩, Subtype.ext (Category.id_comp _)⟩,
          ⟨⟨g.1, inf_le_right⟩, Subtype.ext (Category.id_comp _)⟩, trivial⟩
      cone_maps := fun ⟨V, f⟩ ⟨W, g⟩ a b =>
        ⟨⟨⟨d, (Opens.map (X.map f.1)).obj V.opens⟩, ⟨𝟙 d, by rw [X.map_id]; exact f.2⟩⟩,
          ⟨⟨f.1, le_rfl⟩, Subtype.ext (Category.id_comp _)⟩, Subtype.ext (Hom.ext
            (congrArg Subtype.val (a.2.trans b.2.symm)))⟩ }
  initiallySmall := initiallySmall_of_essentiallySmall _
  jointly_surjective := by
    rintro V R hR ⟨f, hf⟩
    obtain ⟨W, h, hW, hR⟩ := hR _ hf
    exact ⟨_, _, hR, ⟨f, hW⟩, Subtype.ext (Category.comp_id _)⟩

namespace DiagramSheaf

variable {k : Type u} [Ring k] {d : D} (x : X.obj d) {M : ModuleCat.{u} k}

/-- The stalk of a skyscraper sheaf at its point. -/
theorem not_isZero_stalk_skyscraper (hM : ¬ IsZero M) : ¬ IsZero ((moduleStalk k x).obj
    ((restrict X k d).obj ((DiagramOpen.point x).skyscraperSheaf M))) := by
  intro h
  let F := (restrict X k d).obj ((DiagramOpen.point x).skyscraperSheaf M)
  refine hM (ModuleCat.isZero_iff_subsingleton.2 ⟨fun m m' => ?_⟩)
  let s : M ⟶ F.obj.obj (op ⊤) := Pi.lift fun _ => 𝟙 M
  obtain ⟨W, hW, i, j, e⟩ := TopCat.Presheaf.germ_eq F.obj (U := ⊤) (V := ⊤) x trivial trivial
    (s m) (s m') ((ModuleCat.subsingleton_of_isZero h).elim _ _)
  let f : (DiagramOpen.point x).fiber.obj ⟨d, W⟩ := ⟨𝟙 d, by rw [X.map_id]; exact hW⟩
  have hs (l : W ⟶ ⊤) : s ≫ F.obj.map l.op ≫ Pi.π _ f = 𝟙 M :=
    (congrArg (s ≫ ·) ((Pi.map'_comp_π _ _ f).trans (Category.comp_id _))).trans (Pi.lift_π _ _)
  have h₁ := congrArg (Pi.π (fun _ : (DiagramOpen.point x).fiber.obj ⟨d, W⟩ => M) f) e
  exact (congrArg (· m) (hs i)).symm.trans (h₁.trans (congrArg (· m') (hs j)))

/-- The stalk of a skyscraper sheaf at another point. -/
theorem isZero_stalk_skyscraper {d' : D} {y : X.obj d'} {V : Opens (X.obj d')} (hy : y ∈ V)
    (h : ∀ f : d ⟶ d', X.map f x ∉ V) : IsZero ((moduleStalk k y).obj
      ((restrict X k d').obj ((DiagramOpen.point x).skyscraperSheaf M))) := by
  let F := (restrict X k d').obj ((DiagramOpen.point x).skyscraperSheaf M)
  refine ModuleCat.isZero_iff_subsingleton.2 ⟨fun a b => ?_⟩
  have hF {W : Opens (X.obj d')} (hW : W ≤ V) : IsZero (F.obj.obj (op W)) :=
    (IsZero.iff_id_eq_zero _).2 (Pi.hom_ext _ _ fun f => (h f.1 (hW f.2)).elim)
  have h₀ (a : (moduleStalk k y).obj F) : a = 0 := by
    obtain ⟨W, hWV, hW, s, rfl⟩ := TopCat.Presheaf.exists_le_germ_eq F.obj a hy
    rw [(ModuleCat.subsingleton_of_isZero (hF hWV)).elim s 0, map_zero]
    rfl
  exact (h₀ a).trans (h₀ b).symm

end DiagramSheaf

end ComplementaryLemmas
