import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.DiscreteBase
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ProductArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HoPoint
import Canon.Lemmas.HigherFusion.Condensation.EnrichedNerve

/-!
# The homotopy categories of morphisms of a strictly enriched category

A category enriched in simplicial spaces whose objects of morphisms are Segal spaces composes
classes of 2-morphisms horizontally, through the product of the objects of morphisms.  Horizontal
composition is functorial in pairs and associative.

## Main definitions

* `HigherFusion.homRow`: the simplicial space of morphisms between two objects.
* `HigherFusion.prodHom`: the morphism of the homotopy category of a product given by a pair.
* `HigherFusion.hcomp`: horizontal composition.

## Main results

* `HigherFusion.hcomp_comp`: interchange.
* `HigherFusion.hcomp_assoc`: associativity.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherFusion

open HigherCat

section Product

variable {Z₁ Z₂ : SimplicialObject SSet.{u}} {h₁ : IsSegalSpace Z₁} {h₂ : IsSegalSpace Z₂}

/-- A pair of points as a point of the product. -/
abbrev prodObj (p : HoPoint h₁) (q : HoPoint h₂) : HoPoint (Bridge.isSegalSpace_tensor h₁ h₂) :=
  ⟨(p.point, q.point)⟩

variable {p q r : HoPoint h₁} {p' q' r' : HoPoint h₂}

theorem exists_prodHom (f : p ⟶ q) (g : p' ⟶ q') :
    ∃ k : prodObj p p' ⟶ prodObj q q', (HoPoint.arrow k).map (fst Z₁ Z₂) = HoPoint.arrow f ∧
      (HoPoint.arrow k).map (snd Z₁ Z₂) = HoPoint.arrow g := by
  obtain ⟨w, hs, ht, hf, hg⟩ := HoArrow.exists_map_fst_snd (HoPoint.arrow f) (HoPoint.arrow g)
    (x := (prodObj p p').point) (y := (prodObj q q').point) rfl rfl rfl rfl
  obtain ⟨k, rfl⟩ := HoPoint.exists_arrow_eq w hs ht
  exact ⟨k, hf, hg⟩

/-- The morphism of the product given by a pair of morphisms. -/
noncomputable def prodHom (f : p ⟶ q) (g : p' ⟶ q') : prodObj p p' ⟶ prodObj q q' :=
  (exists_prodHom f g).choose

theorem arrow_prodHom_fst (f : p ⟶ q) (g : p' ⟶ q') :
    (HoPoint.arrow (prodHom f g)).map (fst Z₁ Z₂) = HoPoint.arrow f :=
  (exists_prodHom f g).choose_spec.1

theorem arrow_prodHom_snd (f : p ⟶ q) (g : p' ⟶ q') :
    (HoPoint.arrow (prodHom f g)).map (snd Z₁ Z₂) = HoPoint.arrow g :=
  (exists_prodHom f g).choose_spec.2

/-- An arrow of a product is that of the pair of its images. -/
theorem eq_arrow_prodHom {f : p ⟶ q} {g : p' ⟶ q'} {w : HoArrow (Z₁ ⊗ Z₂)}
    (hs : w.src = (p.point, p'.point)) (ht : w.tgt = (q.point, q'.point))
    (hf : w.map (fst Z₁ Z₂) = HoPoint.arrow f) (hg : w.map (snd Z₁ Z₂) = HoPoint.arrow g) :
    w = HoPoint.arrow (prodHom f g) :=
  HoArrow.eq_of_map_fst_snd hs ht (hf.trans (arrow_prodHom_fst f g).symm)
    (hg.trans (arrow_prodHom_snd f g).symm)

theorem prodHom_id (p : HoPoint h₁) (p' : HoPoint h₂) :
    prodHom (𝟙 p) (𝟙 p') = 𝟙 (prodObj p p') := by
  refine HoPoint.arrow_injective (eq_arrow_prodHom (f := 𝟙 p) (g := 𝟙 p')
    (w := HoArrow.id (prodObj p p').point) ?_ ?_ ?_ ?_).symm
  · exact HoArrow.src_id _
  · exact HoArrow.tgt_id _
  · exact HoArrow.map_id_arrow _ _
  · exact HoArrow.map_id_arrow _ _

theorem prodHom_comp (f : p ⟶ q) (f' : q ⟶ r) (g : p' ⟶ q') (g' : q' ⟶ r') :
    prodHom (f ≫ f') (g ≫ g') = prodHom f g ≫ prodHom f' g' := by
  have e₁ : ∀ {a b : HoPoint h₁} {a' b' : HoPoint h₂} (u : a ⟶ b) (v : a' ⟶ b'),
      (HoPoint.map (hZ' := h₁) (fst Z₁ Z₂)).map (prodHom u v) = u := fun u v =>
    HoPoint.arrow_injective (arrow_prodHom_fst u v)
  have e₂ : ∀ {a b : HoPoint h₁} {a' b' : HoPoint h₂} (u : a ⟶ b) (v : a' ⟶ b'),
      (HoPoint.map (hZ' := h₂) (snd Z₁ Z₂)).map (prodHom u v) = v := fun u v =>
    HoPoint.arrow_injective (arrow_prodHom_snd u v)
  refine HoPoint.arrow_injective (eq_arrow_prodHom (f := f ≫ f') (g := g ≫ g') rfl rfl ?_ ?_).symm
  · exact congrArg HoPoint.arrow (((HoPoint.map (hZ' := h₁) (fst Z₁ Z₂)).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (e₁ f g) (e₁ f' g')))
  · exact congrArg HoPoint.arrow (((HoPoint.map (hZ' := h₂) (snd Z₁ Z₂)).map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (e₂ f g) (e₂ f' g')))

end Product

/-- Morphisms with the same arrow agree up to the identifications of their ends. -/
theorem comp_eqToHom_eq_of_arrow_eq {Z : SimplicialObject SSet.{u}} {hZ : IsSegalSpace Z}
    {p q p' q' : HoPoint hZ} (s : p ⟶ q) (t : p' ⟶ q') (hp : p = p') (hq : q = q')
    (h : HoPoint.arrow s = HoPoint.arrow t) : s ≫ eqToHom hq = eqToHom hp ≫ t := by
  subst hp hq
  simp [HoPoint.arrow_injective h]

/-- The multi-indices with one entry. -/
def constIndex : SimplexCategory ⥤ (Fin 1 → SimplexCategory) :=
  Functor.pi' fun _ => 𝟭 SimplexCategory

variable {C : Type u} [EnrichedCategory (NUpleSimplicialSpace.{u} 1) C]

/-- The simplicial space of morphisms between two objects. -/
abbrev homRow (a b : C) : SimplicialObject SSet.{u} :=
  constIndex.op ⋙ enrichedHom (n := 1) a b

/-- Composition, on the simplicial spaces of morphisms. -/
def rowComp (a b c : C) : homRow a b ⊗ homRow b c ⟶ homRow a c :=
  Functor.whiskerLeft constIndex.op (enrichedComp (n := 1) a b c)

/-- The identity as a point of a simplicial space of morphisms. -/
def rowId (a : C) : 𝟙_ (SimplicialObject SSet.{u}) ⟶ homRow a a :=
  Functor.whiskerLeft constIndex.op (enrichedId (n := 1) a)

/-- Composition is associative. -/
theorem rowComp_assoc (a b c d : C) :
    (α_ (homRow a b) (homRow b c) (homRow c d)).inv ≫ rowComp a b c ▷ homRow c d ≫
        rowComp a c d = homRow a b ◁ rowComp b c d ≫ rowComp a b d :=
  NatTrans.ext (funext fun k =>
    congrArg (fun t => t.app (constIndex.op.obj k))
      (e_assoc (NUpleSimplicialSpace.{u} 1) (C := C) a b c d))

variable (hS : ∀ a b : C, IsSegalSpace (homRow a b))

/-- The homotopy category of morphisms between two objects. -/
abbrev HomCat (a b : C) : Type u := HoPoint (hS a b)

variable {hS} {a b c d : C}

/-- The composite of two morphisms. -/
def compObj (p : HomCat hS a b) (q : HomCat hS b c) : HomCat hS a c :=
  ⟨((rowComp a b c).app (op ⦋0⦌)).app (op ⦋0⦌) (p.point, q.point)⟩

theorem compObj_assoc (p : HomCat hS a b) (q : HomCat hS b c) (r : HomCat hS c d) :
    compObj (compObj p q) r = compObj p (compObj q r) :=
  congrArg HoPoint.mk (congrArg (fun t => (t.app (op ⦋0⦌)).app (op ⦋0⦌)
    (p.point, (q.point, r.point))) (rowComp_assoc a b c d))

/-- **Horizontal composition** of morphisms of the homotopy categories. -/
noncomputable def hcomp {p q : HomCat hS a b} {p' q' : HomCat hS b c} (f : p ⟶ q) (g : p' ⟶ q') :
    compObj p p' ⟶ compObj q q' :=
  (HoPoint.map (hZ' := hS a c) (rowComp a b c)).map (prodHom f g)

theorem arrow_hcomp {p q : HomCat hS a b} {p' q' : HomCat hS b c} (f : p ⟶ q) (g : p' ⟶ q') :
    HoPoint.arrow (hcomp f g) = (HoPoint.arrow (prodHom f g)).map (rowComp a b c) :=
  HoPoint.arrow_map _ _

/-- **Interchange.** -/
theorem hcomp_comp {p q r : HomCat hS a b} {p' q' r' : HomCat hS b c} (f : p ⟶ q) (f' : q ⟶ r)
    (g : p' ⟶ q') (g' : q' ⟶ r') : hcomp (f ≫ f') (g ≫ g') = hcomp f g ≫ hcomp f' g' :=
  (congrArg (HoPoint.map (hZ' := hS a c) (rowComp a b c)).map (prodHom_comp f f' g g')).trans
    ((HoPoint.map (hZ' := hS a c) (rowComp a b c)).map_comp _ _)

theorem hcomp_id (p : HomCat hS a b) (q : HomCat hS b c) : hcomp (𝟙 p) (𝟙 q) = 𝟙 _ :=
  (congrArg (HoPoint.map (hZ' := hS a c) (rowComp a b c)).map (prodHom_id p q)).trans
    ((HoPoint.map (hZ' := hS a c) (rowComp a b c)).map_id _)

/-- Horizontal composites of isomorphisms are isomorphisms. -/
instance isIso_hcomp {p q : HomCat hS a b} {p' q' : HomCat hS b c} (f : p ⟶ q) (g : p' ⟶ q')
    [IsIso f] [IsIso g] : IsIso (hcomp f g) :=
  ⟨hcomp (inv f) (inv g), by rw [← hcomp_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, hcomp_id],
    by rw [← hcomp_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, hcomp_id]⟩

/-- Horizontal composition is associative. -/
theorem hcomp_assoc {p q : HomCat hS a b} {p' q' : HomCat hS b c} {p'' q'' : HomCat hS c d}
    (f : p ⟶ q) (g : p' ⟶ q') (h : p'' ⟶ q'') :
    hcomp (hcomp f g) h ≫ eqToHom (compObj_assoc q q' q'') =
      eqToHom (compObj_assoc p p' p'') ≫ hcomp f (hcomp g h) := by
  refine comp_eqToHom_eq_of_arrow_eq _ _ _ _ ?_
  let w := HoPoint.arrow (prodHom f (prodHom g h))
  let ψ := (α_ (homRow a b) (homRow b c) (homRow c d)).inv
  have hl : (w.map ψ).map (rowComp a b c ▷ homRow c d) =
      HoPoint.arrow (prodHom (hcomp f g) h) := by
    refine eq_arrow_prodHom rfl rfl ?_ ?_
    · rw [HoArrow.map_map, HoArrow.map_map, whiskerRight_fst, ← Category.assoc,
        ← HoArrow.map_map, arrow_hcomp]
      refine congrArg (HoArrow.map (rowComp a b c)) (eq_arrow_prodHom rfl rfl ?_ ?_)
      · rw [HoArrow.map_map, Category.assoc, associator_inv_fst_fst]
        exact arrow_prodHom_fst f (prodHom g h)
      · rw [HoArrow.map_map, Category.assoc, associator_inv_fst_snd, ← HoArrow.map_map,
          arrow_prodHom_snd, arrow_prodHom_fst]
    · rw [HoArrow.map_map, HoArrow.map_map, whiskerRight_snd, associator_inv_snd,
        ← HoArrow.map_map, arrow_prodHom_snd, arrow_prodHom_snd]
  have hr : w.map (homRow a b ◁ rowComp b c d) = HoPoint.arrow (prodHom f (hcomp g h)) := by
    refine eq_arrow_prodHom rfl rfl ?_ ?_
    · rw [HoArrow.map_map, whiskerLeft_fst]
      exact arrow_prodHom_fst f (prodHom g h)
    · rw [HoArrow.map_map, whiskerLeft_snd, ← HoArrow.map_map, arrow_prodHom_snd, arrow_hcomp]
  rw [arrow_hcomp, arrow_hcomp, ← hl, ← hr, HoArrow.map_map, HoArrow.map_map, HoArrow.map_map]
  exact congrArg (fun t => w.map t) (rowComp_assoc a b c d)

end HigherFusion
