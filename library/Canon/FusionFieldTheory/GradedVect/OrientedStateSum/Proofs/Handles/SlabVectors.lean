/-
The vectors of surfaces cut along a slab, from a reading in bimodule functors.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutSurfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.StepEquation

/-!
# The vectors of cut surfaces

A reading carries the cell of a surface cut in three parts, followed by its long side, to the
pasting of the images of the cells of the parts, naturally in the middle part.  When the edge of
the last vertex is read as an identity this is `FusionFieldTheory.Handles.slabVector`, and a step
at the middle part is read as that step whiskered by the outer parts.

## Main results

* `FusionFieldTheory.Handles.HomReading.map_slab`, `HomReading.slabIso_natural`: **readings of
  cut surfaces.**
* `FusionFieldTheory.Handles.comp_unitSlab_eq_slabVector`: **the vector of a cut surface.**
* `FusionFieldTheory.Handles.comp_unitSlab`: **a step at the slab.**
* `FusionFieldTheory.Handles.comp_eq_slabVector_of_reading`, `map_step_of_reading`: **both, read
  at the four vertices of a slab.**
-/

open CategoryTheory CategoryTheory.Bicategory TensorCat
open scoped CategoryTheory.Bicategory

universe w v u

noncomputable section

namespace FusionFieldTheory.Handles

namespace HomReading

variable {S T : Type*} [Bicategory S] [Bicategory T] {ι : Type*} {a : ι → S} {c : ι → T}
  (E : HomReading a c) {i j l m n : ι} {c₃ : a m ⟶ a n} {r : c m ⟶ c n}
  (u₃ : (E.hom m n).obj c₃ ≅ r)

/-- A side followed by the edge of the last vertex, read. -/
def legIso {y : ι} (s : a y ⟶ a m) : (E.hom y n).obj (s ≫ c₃) ≅ (E.hom y m).obj s ≫ r :=
  (E.compIso s c₃).symm ≪≫ whiskerLeftIso _ u₃

/-- The reading of a side with the last edge is natural in the side. -/
theorem legIso_natural {y : ι} {s s' : a y ⟶ a m} (η : s ⟶ s') :
    (E.hom y n).map (η ▷ c₃) ≫ (E.legIso u₃ s').hom =
      (E.legIso u₃ s).hom ≫ (E.hom y m).map η ▷ r := by
  have h : (E.hom y n).map (η ▷ c₃) ≫ (E.compIso s' c₃).inv =
      (E.compIso s c₃).inv ≫ (E.hom y m).map η ▷ (E.hom m n).obj c₃ := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, E.compIso_natural_left]
  simp only [legIso, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, reassoc_of% h,
    ← whisker_exchange, Category.assoc]

variable {s s' : a i ⟶ a m} {p : a i ⟶ a j} {d d' : a j ⟶ a l} {q : a l ⟶ a m}

/-- The long side of a surface cut twice as the composite of the parts, read. -/
def slabIso (e : s ≫ c₃ ≅ p ≫ d ≫ q ≫ c₃) : (E.hom i m).obj s ≫ r ≅
    (E.hom i j).obj p ≫ (E.hom j l).obj d ≫ (E.hom l m).obj q ≫ r :=
  (E.legIso u₃ s).symm ≪≫ (E.hom i n).mapIso e ≪≫ E.cutIso p (q ≫ c₃) d ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ (E.legIso u₃ q))

/-- **A cut surface is read as the pasting of its parts.** -/
theorem map_slab (e : s ≫ c₃ ≅ p ≫ d ≫ q ≫ c₃) {x : a i ⟶ a n} {b₁ : a j ⟶ a n}
    {b₂ : a l ⟶ a n} (gp : x ⟶ p ≫ b₁) (γ : b₁ ⟶ d ≫ b₂) (g₃ : b₂ ⟶ q ≫ c₃)
    (v : x ⟶ s ≫ c₃) (h : v ≫ e.hom = gp ≫ p ◁ (γ ≫ d ◁ g₃)) :
    ((E.hom i n).map v ≫ (E.legIso u₃ s).hom) ≫ (E.slabIso u₃ e).hom =
      ((E.hom i n).map gp ≫ (E.compIso p b₁).inv) ≫ (E.hom i j).obj p ◁
        (((E.hom j n).map γ ≫ (E.compIso d b₂).inv) ≫
          (E.hom j l).obj d ◁ ((E.hom l n).map g₃ ≫ (E.legIso u₃ q).hom)) := by
  have h' := E.map_paste p (q ≫ c₃) gp γ g₃
  rw [← h, Functor.map_comp, Category.assoc] at h'
  simp only [slabIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc] at h' ⊢
  rw [reassoc_of% h']

/-- **A step at the middle part is read as the step whiskered by the outer parts.** -/
theorem slabIso_natural (e : s ≫ c₃ ≅ p ≫ d ≫ q ≫ c₃) (e' : s' ≫ c₃ ≅ p ≫ d' ≫ q ≫ c₃)
    (u : s ⟶ s') (η : d ⟶ d') (h : u ▷ c₃ ≫ e'.hom = e.hom ≫ p ◁ η ▷ (q ≫ c₃)) :
    (E.hom i m).map u ▷ r ≫ (E.slabIso u₃ e').hom =
      (E.slabIso u₃ e).hom ≫
        (E.hom i j).obj p ◁ (E.hom j l).map η ▷ ((E.hom l m).obj q ≫ r) := by
  have hu : (E.hom i m).map u ▷ r ≫ (E.legIso u₃ s').inv =
      (E.legIso u₃ s).inv ≫ (E.hom i n).map (u ▷ c₃) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, E.legIso_natural]
  simp only [slabIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, whiskerLeftIso_hom,
    Category.assoc, reassoc_of% hu]
  have hc := E.cutIso_natural p (q ≫ c₃) η
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc] at hc
  rw [← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc, reassoc_of% hc]
  simp only [← whiskerLeft_comp, whisker_exchange]

end HomReading

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {o Q : FinBimodCat k C D}
  {p : o ⟶ Q} {q : Q ⟶ o} {d d' : Q ⟶ Q} {θ θ' : o ⟶ o}

/-- An isomorphism with composites ending in an identity, without it. -/
def unitSlab (e : θ ≫ 𝟙 o ≅ p ≫ d ≫ q ≫ 𝟙 o) : θ ≅ p ≫ d ≫ q :=
  (ρ_ θ).symm ≪≫ e ≪≫ whiskerLeftIso p (whiskerLeftIso d (ρ_ q))

/-- **The vector of a cut surface.** -/
theorem comp_unitSlab_eq_slabVector {b₁ b₂ : Q ⟶ o} (e : θ ≫ 𝟙 o ≅ p ≫ d ≫ q ≫ 𝟙 o)
    (gp : 𝟙 o ⟶ p ≫ b₁) (γ : b₁ ⟶ d ≫ b₂) (g₃ : b₂ ⟶ q ≫ 𝟙 o) (v : 𝟙 o ⟶ θ ≫ 𝟙 o)
    (h : v ≫ e.hom = gp ≫ p ◁ (γ ≫ d ◁ g₃)) :
    (v ≫ (ρ_ θ).hom) ≫ (unitSlab e).hom = slabVector gp (g₃ ≫ (ρ_ q).hom) γ := by
  simp only [unitSlab, slabVector, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% h, whiskerLeft_comp]

/-- **A step at the slab** acts on the middle part alone. -/
theorem comp_unitSlab (e : θ ≫ 𝟙 o ≅ p ≫ d ≫ q ≫ 𝟙 o) (e' : θ' ≫ 𝟙 o ≅ p ≫ d' ≫ q ≫ 𝟙 o)
    (u : θ ⟶ θ') (η : d ⟶ d') (h : u ▷ 𝟙 o ≫ e'.hom = e.hom ≫ p ◁ η ▷ (q ≫ 𝟙 o)) :
    u ≫ (unitSlab e').hom = (unitSlab e).hom ≫ p ◁ η ▷ q := by
  simp only [unitSlab, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, Category.assoc,
    rightUnitor_inv_naturality_assoc, reassoc_of% h, ← whiskerLeft_comp, whisker_exchange]

variable (o Q) in
/-- The bimodule categories at the four vertices of a slab and at the last point. -/
def slabCats : Option (Fin 4) → FinBimodCat k C D
  | Option.some 1 => Q
  | Option.some 2 => Q
  | _ => o

variable {S : Type*} [Bicategory S] {a : Option (Fin 4) → S} (E : HomReading a (slabCats o Q))

/-- **The vector of a surface cut along a slab is read as the slab vector of its parts.** -/
theorem comp_eq_slabVector_of_reading {s : a (some 0) ⟶ a (some 3)} {p : a (some 0) ⟶ a (some 1)}
    {d : a (some 1) ⟶ a (some 2)} {q : a (some 2) ⟶ a (some 3)} {c₀ : a (some 0) ⟶ a none}
    {b₁ : a (some 1) ⟶ a none} {b₂ : a (some 2) ⟶ a none} {c₃ : a (some 3) ⟶ a none}
    (u₀ : 𝟙 o ⟶ (E.hom (some 0) none).obj c₀) (u₃ : (E.hom (some 3) none).obj c₃ ≅ 𝟙 o)
    (e : s ≫ c₃ ≅ p ≫ d ≫ q ≫ c₃) (gp : c₀ ⟶ p ≫ b₁) (γ : b₁ ⟶ d ≫ b₂) (g₃ : b₂ ⟶ q ≫ c₃)
    (v : c₀ ⟶ s ≫ c₃) (h : v ≫ e.hom = gp ≫ p ◁ (γ ≫ d ◁ g₃)) :
    ((u₀ ≫ (E.hom (some 0) none).map v ≫ (E.legIso u₃ s).hom) ≫ (ρ_ _).hom) ≫
        (unitSlab
          (E.slabIso (i := some 0) (j := some 1) (l := some 2) (m := some 3) u₃ e)).hom =
      slabVector (u₀ ≫ (E.hom (some 0) none).map gp ≫ (E.compIso p b₁).inv)
        (((E.hom (some 2) none).map g₃ ≫ (E.legIso u₃ q).hom) ≫ (ρ_ _).hom)
        ((E.hom (some 1) none).map γ ≫ (E.compIso d b₂).inv) := by
  refine comp_unitSlab_eq_slabVector _ _ _ _ _ ?_
  exact (Category.assoc _ _ _).trans
    ((congrArg (u₀ ≫ ·) (E.map_slab u₃ e gp γ g₃ v h)).trans (Category.assoc _ _ _).symm)

/-- **A step at a slab is read as the step at the slab alone.** -/
theorem map_step_of_reading {s s' : a (some 0) ⟶ a (some 3)} {p : a (some 0) ⟶ a (some 1)}
    {d d' : a (some 1) ⟶ a (some 2)} {q : a (some 2) ⟶ a (some 3)}
    {c₃ : a (some 3) ⟶ a none} (u₃ : (E.hom (some 3) none).obj c₃ ≅ 𝟙 o)
    (e : s ≫ c₃ ≅ p ≫ d ≫ q ≫ c₃) (e' : s' ≫ c₃ ≅ p ≫ d' ≫ q ≫ c₃) (u : s ⟶ s') (η : d ⟶ d')
    (h : u ▷ c₃ ≫ e'.hom = e.hom ≫ p ◁ η ▷ (q ≫ c₃)) :
    (E.hom (some 0) (some 3)).map u ≫ (unitSlab
          (E.slabIso (i := some 0) (j := some 1) (l := some 2) (m := some 3) u₃ e')).hom =
      (unitSlab (E.slabIso (i := some 0) (j := some 1) (l := some 2) (m := some 3) u₃ e)).hom ≫
        (E.hom (some 0) (some 1)).obj p ◁ (E.hom (some 1) (some 2)).map η ▷
          (E.hom (some 2) (some 3)).obj q :=
  comp_unitSlab _ _ _ _ (E.slabIso_natural u₃ e e' u η h)

end FusionFieldTheory.Handles
