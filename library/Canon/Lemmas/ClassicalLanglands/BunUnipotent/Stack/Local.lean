import Canon.ClassicalLanglands.AlgebraicStack
import Canon.ClassicalLanglands.Bun
import Mathlib.CategoryTheory.Sites.Canonical

/-!
# Maps out of the total spaces of a family of bundles are local

A based functor from the test schemes over `S` to families of torsors gives a torsor over every
`T → S`. For a covering sieve of `S` and a subcanonical topology the maps out of its total space,
or out of its product with a fixed scheme, are determined by their restrictions to the members of
the sieve, and compatible maps on the members glue.

## Main results

* `ClassicalLanglands.Bun.hom_ext_of_sieve`: maps agreeing on the members agree.
* `ClassicalLanglands.Bun.exists_glue`: compatible maps glue.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite

namespace ClassicalLanglands.Bun

variable {B : Scheme.{u}} {C G : Over B} [GrpObj G] {S : Over B}
  (F : BasedFunctor (BasedCategory.ofFunctor (Over.forget S))
    (BasedCategory.ofFunctor (Bun.toBase (C := C) (G := G))))

/-- The bundle of a family at a test scheme over `S`. -/
abbrev familyObj (a : Over S) : Bun C G :=
  F.obj a

/-- The map of bundles of a family along a map of test schemes over `S`. -/
abbrev familyMap {a b : Over S} (f : a ⟶ b) : familyObj F a ⟶ familyObj F b :=
  F.map f

theorem familyObj_base (a : Over S) : (familyObj F a).base = a.left :=
  F.w_obj a

/-- The map from the total space of the bundle at `a` to the test scheme. -/
def structMap (a : Over S) : (familyObj F a).torsor.tot ⟶ a.left :=
  (familyObj F a).torsor.proj ≫ snd _ _ ≫ eqToHom (familyObj_base F a)

theorem familyMap_base {a b : Over S} (f : a ⟶ b) :
    (familyMap F f).base ≫ eqToHom (familyObj_base F b) =
      eqToHom (familyObj_base F a) ≫ f.left := by
  have e := Functor.congr_hom F.w f
  change (familyMap F f).base = eqToHom _ ≫ f.left ≫ eqToHom _ at e
  rw [e, Category.assoc, Category.assoc]
  erw [eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The maps to the test schemes commute with the maps of the family. -/
@[reassoc]
theorem familyMap_structMap {a b : Over S} (f : a ⟶ b) :
    (familyMap F f).map.hom ≫ structMap F b = structMap F a ≫ f.left := by
  simp only [structMap]
  rw [reassoc_of% (familyMap F f).map.isPullback.w, whiskerLeft_snd_assoc, familyMap_base]
  simp only [Category.assoc]

/-- A map into the total space at `a` is given by its composite with a map of the family and by
its map to the test scheme. -/
theorem familyMap_ext {a b : Over S} (f : a ⟶ b) {V : Over B}
    {σ τ : V ⟶ (familyObj F a).torsor.tot}
    (h : σ ≫ (familyMap F f).map.hom = τ ≫ (familyMap F f).map.hom)
    (h' : σ ≫ structMap F a = τ ≫ structMap F a) : σ = τ := by
  refine (familyMap F f).map.isPullback.hom_ext h (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · have := h =≫ ((familyObj F b).torsor.proj ≫ fst C _)
    simp only [Category.assoc, reassoc_of% (familyMap F f).map.isPullback.w,
      whiskerLeft_fst] at this
    simpa using this
  · rw [← cancel_mono (eqToHom (familyObj_base F a))]
    simpa [structMap] using h'

/-- A map into the total space at `b` whose map to the test scheme factors through `a → b` lifts
to the total space at `a`. -/
theorem exists_familyMap_lift {a b : Over S} (f : a ⟶ b) {V : Over B}
    (g : V ⟶ (familyObj F b).torsor.tot) (w : V ⟶ a.left)
    (hw : w ≫ f.left = g ≫ structMap F b) :
    ∃ σ : V ⟶ (familyObj F a).torsor.tot,
      σ ≫ (familyMap F f).map.hom = g ∧ σ ≫ structMap F a = w := by
  let y : V ⟶ C ⊗ (familyObj F a).base := lift (g ≫ (familyObj F b).torsor.proj ≫ fst C _)
    (w ≫ eqToHom (familyObj_base F a).symm)
  have hy : g ≫ (familyObj F b).torsor.proj = y ≫ C ◁ (familyMap F f).base := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [y]
    · rw [← cancel_mono (eqToHom (familyObj_base F b))]
      simp only [y, Category.assoc, whiskerLeft_snd_assoc, lift_snd_assoc, familyMap_base,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hw]
      rfl
  refine ⟨(familyMap F f).map.isPullback.lift g y hy, IsPullback.lift_fst _ _ _ _, ?_⟩
  simp [structMap, y]

variable (J : GrothendieckTopology (Over B)) [J.Subcanonical] {R : Sieve S}

/-- Maps out of the product of the total space at `a` with `Q` are equal as soon as they are on
the members of a covering sieve. -/
theorem hom_ext_of_sieve_tensor (hR : R ∈ J S) (a : Over S) {Q W : Over B}
    {u v : (familyObj F a).torsor.tot ⊗ Q ⟶ W}
    (h : ∀ (b : Over S) (f : b ⟶ a), R b.hom →
      (familyMap F f).map.hom ▷ Q ≫ u = (familyMap F f).map.hom ▷ Q ≫ v) : u = v := by
  refine ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj W))
    _ (J.pullback_stable (fst _ Q ≫ structMap F a ≫ a.hom) hR)).isSeparatedFor.ext fun V g hg => ?_
  let f : Over.mk (g ≫ fst _ Q ≫ structMap F a ≫ a.hom) ⟶ a :=
    Over.homMk (g ≫ fst _ Q ≫ structMap F a) (by simp)
  obtain ⟨σ, hσ, -⟩ := exists_familyMap_lift F f (g ≫ fst _ Q) (𝟙 V) (by simp [f])
  have e : g = lift σ (g ≫ snd _ Q) ≫ (familyMap F f).map.hom ▷ Q := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [hσ]
  change g ≫ u = g ≫ v
  rw [e, Category.assoc, Category.assoc, h _ f hg]

/-- Maps out of the total space at `a` are equal as soon as they are on the members of a covering
sieve. -/
theorem hom_ext_of_sieve (hR : R ∈ J S) (a : Over S) {W : Over B}
    {u v : (familyObj F a).torsor.tot ⟶ W}
    (h : ∀ (b : Over S) (f : b ⟶ a), R b.hom →
      (familyMap F f).map.hom ≫ u = (familyMap F f).map.hom ≫ v) : u = v := by
  refine ((GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj W))
    _ (J.pullback_stable (structMap F a ≫ a.hom) hR)).isSeparatedFor.ext fun V g hg => ?_
  let f : Over.mk (g ≫ structMap F a ≫ a.hom) ⟶ a :=
    Over.homMk (g ≫ structMap F a) (by simp)
  obtain ⟨σ, hσ, -⟩ := exists_familyMap_lift F f g (𝟙 V) (by simp [f])
  change g ≫ u = g ≫ v
  rw [← hσ, Category.assoc, Category.assoc, h _ f hg]

/-- Compatible maps on the members of a covering sieve glue to a map out of every total space. -/
theorem exists_glue (hR : R ∈ J S) {W : Over B}
    (c : ∀ b : Over S, R b.hom → ((familyObj F b).torsor.tot ⟶ W))
    (hc : ∀ (b b' : Over S) (j : b' ⟶ b) (hb : R b.hom) (hb' : R b'.hom),
      (familyMap F j).map.hom ≫ c b hb = c b' hb') (a : Over S) :
    ∃ φ : (familyObj F a).torsor.tot ⟶ W, ∀ (b : Over S) (f : b ⟶ a) (hb : R b.hom),
      (familyMap F f).map.hom ≫ φ = c b hb := by
  let T := R.pullback (structMap F a ≫ a.hom)
  have hT : T ∈ J _ := J.pullback_stable _ hR
  let piece {V : Over B} (g : V ⟶ (familyObj F a).torsor.tot) : Over S :=
    Over.mk (g ≫ structMap F a ≫ a.hom)
  let toA {V : Over B} (g : V ⟶ (familyObj F a).torsor.tot) : piece g ⟶ a :=
    Over.homMk (g ≫ structMap F a) (by simp [piece])
  have hlift {V : Over B} (g : V ⟶ (familyObj F a).torsor.tot) :=
    exists_familyMap_lift F (toA g) g (𝟙 V) (by simp [toA])
  choose σ hσ hσ' using @hlift
  let x : Presieve.FamilyOfElements (yoneda.obj W) T.arrows := fun V g hg => σ g ≫ c (piece g) hg
  have hx : x.Compatible := by
    refine (Presieve.compatible_iff_sieveCompatible x).mpr fun V V' g j hg => ?_
    let j' : piece (j ≫ g) ⟶ piece g := Over.homMk j (by simp [piece])
    have hcomp : (familyMap F j').map.hom ≫ (familyMap F (toA g)).map.hom =
        (familyMap F (toA (j ≫ g))).map.hom := by
      have e : j' ≫ toA g = toA (j ≫ g) := Over.OverMorphism.ext (Category.assoc _ _ _).symm
      rw [← comp_hom, ← show familyMap F (j' ≫ toA g) = familyMap F j' ≫ familyMap F (toA g) from
        F.map_comp _ _, e]
    have key : σ (j ≫ g) ≫ (familyMap F j').map.hom = j ≫ σ g := by
      refine familyMap_ext F (toA g) ?_ ?_
      · rw [Category.assoc, hcomp, hσ, Category.assoc, hσ]
      · rw [Category.assoc, familyMap_structMap, reassoc_of% hσ', Category.assoc, hσ',
          Category.comp_id]
        rfl
    change σ (j ≫ g) ≫ c (piece (j ≫ g)) _ = j ≫ σ g ≫ c (piece g) hg
    rw [← hc _ _ j' hg (by simpa [piece] using R.downward_closed hg j),
      reassoc_of% key]
  have hs := (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := J)
    (yoneda.obj W)) _ hT
  refine ⟨hs.amalgamate x hx, fun b f hb => ?_⟩
  let g := (familyMap F f).map.hom
  have hg : T g := by
    have := R.downward_closed hb (structMap F b)
    change R (g ≫ structMap F a ≫ a.hom)
    rwa [reassoc_of% (familyMap_structMap F f), Over.w f]
  let j : piece g ⟶ b := Over.homMk (structMap F b) (by
    change structMap F b ≫ b.hom = g ≫ structMap F a ≫ a.hom
    rw [reassoc_of% (familyMap_structMap F f), Over.w f])
  have hcomp : (familyMap F j).map.hom ≫ g = (familyMap F (toA g)).map.hom := by
    have e : j ≫ f = toA g := Over.OverMorphism.ext (familyMap_structMap F f).symm
    rw [← comp_hom, ← show familyMap F (j ≫ f) = familyMap F j ≫ familyMap F f from
      F.map_comp _ _, e]
  have key : σ g ≫ (familyMap F j).map.hom = 𝟙 _ := by
    refine familyMap_ext F f ?_ ?_
    · rw [Category.assoc, hcomp, hσ, Category.id_comp]
    · rw [Category.assoc, familyMap_structMap, reassoc_of% hσ', Category.id_comp]
      rfl
  refine (hs.valid_glue hx g hg).trans ?_
  change σ g ≫ c (piece g) hg = _
  rw [← hc b (piece g) j hb hg, reassoc_of% key]

end ClassicalLanglands.Bun
