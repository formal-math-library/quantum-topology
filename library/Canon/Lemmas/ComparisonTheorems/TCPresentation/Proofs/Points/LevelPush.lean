import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Points.LevelPoints

/-!
# Images of points of level diagrams at places

A morphism of level diagrams sends the points of a level diagram at places to points, and these are
restricted.  The transformation of the diagrams in `Rex_k` takes the spine of a point to the spine
of its image.

## Main definitions

* `ComparisonTheorems.TCPresentation.Points.levelPush`: the images of points.
* `ComparisonTheorems.TCPresentation.Points.levelSpineIso`: their spines.
-/

universe w u

noncomputable section

open CategoryTheory Simplicial SSet Canon

namespace ComparisonTheorems.TCPresentation.Points

variable {k : Type w} [Field k] {m a : ℕ} {L M : LevelData k m (Fin (a + 1))} (G : LevelHom L M)

namespace Place

variable {p q s : Place.{u} m a}

/-- The images of points under a morphism of level diagrams are restricted. -/
def moveSquare (u : p ⟶ q) : move G (𝟙 p) ⋙ move (LevelHom.id M) u ≅
    move (LevelHom.id L) u ⋙ move G (𝟙 q) :=
  moveComp (LevelHom.compIdIso G) (Category.id_comp u) ≪≫
    (moveComp (LevelHom.idCompIso G) (Category.comp_id u)).symm

/-- The images of points are restricted compatibly with composition. -/
theorem moveSquare_comp {u : p ⟶ q} {v : q ⟶ s} {uv : p ⟶ s} (h : u ≫ v = uv)
    (x : LevelPoint (L.pullback p.colourMap p.index)) :
    (moveComp (LevelHom.idCompIso (LevelHom.id M)) h).hom.app ((move G (𝟙 p)).obj x) ≫
        (moveSquare G uv).hom.app x =
      (move (LevelHom.id M) v).map ((moveSquare G u).hom.app x) ≫
        (moveSquare G v).hom.app ((move (LevelHom.id L) u).obj x) ≫
          (move G (𝟙 s)).map ((moveComp (LevelHom.idCompIso (LevelHom.id L)) h).hom.app x) := by
  subst h
  induction u using Hom.ind
  induction v using Hom.ind
  refine LevelPoint.hom_ext fun S => point_hom_ext fun i j h => ?_
  change (𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _) ≫
    ((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _) ≫ ((G.hom _).app _ _ _).map (𝟙 _ ≫ 𝟙 _)
  simp only [Category.id_comp]
  exact ((congrArg _ (Category.id_comp _)).trans (CategoryTheory.Functor.map_id _ _)).symm

/-- An equation with isomorphisms. -/
theorem square_aux {C : Type*} [Category C] {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : C} {a : x₀ ⟶ x₁}
    {b : x₁ ⟶ x₂} {c : x₂ ⟶ x₃} {d : x₀ ⟶ x₄} {e : x₄ ⟶ x₃} {i : x₅ ≅ x₃} {f : x₆ ⟶ x₇}
    {g : x₇ ⟶ x₅} {h : x₆ ≅ x₄} (H : d ≫ e = a ≫ b ≫ c) (H' : h.hom ≫ e = f ≫ g ≫ i.hom) :
    a ≫ b ≫ c ≫ i.inv = (d ≫ h.inv) ≫ f ≫ g := by
  have H'' : f ≫ g = h.hom ≫ e ≫ i.inv := by
    rw [← Category.assoc, H', Category.assoc, Category.assoc, i.hom_inv_id, Category.comp_id]
  rw [H'', Category.assoc, h.inv_hom_id_assoc, ← Category.assoc d, H]
  simp

/-- The spines of the images of points are the images of the spines. -/
theorem moveSquare_spine {u : p ⟶ q} (x : LevelPoint (L.pullback p.colourMap p.index)) :
    (arrow (LevelHom.id M) u).functor.map ((arrowIso G (𝟙 p)).hom.app x) ≫
        (arrowIso (LevelHom.id M) u).hom.app ((move G (𝟙 p)).obj x) ≫
          (q.spine M).map ((moveSquare G u).hom.app x) =
      (levelSquare G u).inv.natTrans.app ((p.spine L).obj x) ≫
        (arrow G (𝟙 q)).functor.map ((arrowIso (LevelHom.id L) u).hom.app x) ≫
          (arrowIso G (𝟙 q)).hom.app ((move (LevelHom.id L) u).obj x) := by
  refine (congrArg (_ ≫ _ ≫ ·) ((q.spine M).map_comp _ _)).trans ?_
  exact square_aux
    (i := (q.spine M).mapIso ((moveComp (LevelHom.idCompIso G) (Category.comp_id u)).app x))
    (h := (natIso (arrowComp (LevelHom.idCompIso G) (Category.comp_id u))).app ((p.spine L).obj x))
    (arrowComp_hom_app (LevelHom.compIdIso G) (Category.id_comp u) x)
    (arrowComp_hom_app (LevelHom.idCompIso G) (Category.comp_id u) x)

end Place

section

variable {K : SSet.{u}} (P : K ⟶ nerve (Place.{u} m a))

set_option maxHeartbeats 1000000 in
/-- The images of points under a morphism of level diagrams. -/
def levelPush : CatTrans (levelPoints P L) (levelPoints P M) :=
  ⟨fun s => Place.move G (𝟙 (placeAt P s)),
    fun e => Place.moveSquare G (placeHom P e),
    fun t x => (Place.moveSquare_comp G (placeHom_comp P t) x :)⟩

end

variable {K : SSet.{w + 2}} (P : K ⟶ nerve (Place.{w + 2} m a))

/-- The transformation of a morphism of level diagrams takes the spine of a point to the spine of
its image. -/
def levelSpineIso : (levelSpine P L).comp (totalTrans ((levelTrans P L M).obj G)) ≅
    (levelPush G P).comp (levelSpine P M) :=
  CatTrans.isoMk (fun s => Place.arrowIso G (𝟙 (placeAt P s))) fun {s t} e x => by
    refine (congrArg (_ ≫ ·) (CatTrans.compNaturality_hom_app _ _ e x)).trans ?_
    refine (Place.moveSquare_spine G (u := placeHom P e) x).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ (Place.arrowIso G (𝟙 (placeAt P t))).hom.app _)
      (CatTrans.compNaturality_hom_app _ _ e x)).symm
    exact (Category.assoc _ _ _).symm

end ComparisonTheorems.TCPresentation.Points
