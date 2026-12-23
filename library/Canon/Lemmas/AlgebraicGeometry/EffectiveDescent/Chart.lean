/-
Descent data of affine morphisms on a sieve, over a chart.
-/
import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.AffineBase
import Canon.Lemmas.AlgebraicGeometry.EffectiveDescent.Cartesian
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equifibered

/-!
# Descent data on a sieve over a chart

Descent data of affine schemes relative to a sieve `R` on a scheme `Y` are an equifibered natural
transformation `p : F ⟶ R.arrows.diagram` with affine components.  A solution over `f : T ⟶ Y`
is an affine scheme over `T` restricting to the data along every member of the sieve that factors
through `f`.  Over an affine `T` that has a faithfully flat affine chart in the sieve there is a
solution, and it is initial among cocones.

## Main results

* `AlgebraicGeometry.SieveDescent.Solution`.
* `AlgebraicGeometry.SieveDescent.Solution.existsUnique_desc`.
* `AlgebraicGeometry.SieveDescent.exists_solution_of_hasChart`.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.SieveDescent

variable {Y : Scheme.{u}} {R : Sieve Y}

/-- An object of the category of a sieve. -/
abbrev obj {U : Scheme.{u}} (g : U ⟶ Y) (hg : R g) : R.arrows.category :=
  R.arrows.categoryMk g hg

/-- A morphism of the category of a sieve. -/
abbrev homMk {i j : R.arrows.category} (v : i.obj.left ⟶ j.obj.left)
    (h : v ≫ j.obj.hom = i.obj.hom) : i ⟶ j :=
  ObjectProperty.homMk (Over.homMk v h)

/-- Two morphisms of the category of a sieve agree if their maps of schemes do. -/
theorem hom_ext {i j : R.arrows.category} {a b : i ⟶ j} (h : a.hom.left = b.hom.left) : a = b :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext h)

variable {F : R.arrows.category ⥤ Scheme.{u}} (p : F ⟶ R.arrows.diagram)

/-- The component of descent data at a member of the sieve, as a map to its source. -/
def component (i : R.arrows.category) : F.obj i ⟶ i.obj.left :=
  p.app i

/-- The components are natural. -/
@[reassoc]
theorem component_naturality {i j : R.arrows.category} (a : i ⟶ j) :
    F.map a ≫ component p j = component p i ≫ a.hom.left :=
  p.naturality a

variable {p} in
/-- The data over a map of members are base changes. -/
theorem isPullback_component (hp : p.Equifibered) {i j : R.arrows.category} (a : i ⟶ j) :
    IsPullback (F.map a) (component p i) (component p j) a.hom.left :=
  hp a

/-- A solution of the descent data over `f : T ⟶ Y`. -/
structure Solution {T : Scheme.{u}} (f : T ⟶ Y) where
  /-- The descended scheme. -/
  tot : Scheme.{u}
  /-- Its map to the base. -/
  proj : tot ⟶ T
  /-- The descended scheme is affine over the base. -/
  isAffineHom : IsAffineHom proj
  /-- The maps from the data. -/
  map (i : R.arrows.category) (g : i.obj.left ⟶ T) (h : g ≫ f = i.obj.hom) : F.obj i ⟶ tot
  /-- The maps are compatible. -/
  map_comp {i j : R.arrows.category} (a : i ⟶ j) (g : j.obj.left ⟶ T) (h : g ≫ f = j.obj.hom) :
    F.map a ≫ map j g h =
      map i (a.hom.left ≫ g) ((Category.assoc _ _ _).trans (by rw [h]; exact Over.w a.hom))
  /-- The data are base changes of the descended scheme. -/
  isPullback (i : R.arrows.category) (g : i.obj.left ⟶ T) (h : g ≫ f = i.obj.hom) :
    IsPullback (map i g h) (component p i) proj g

/-- A chart of `f : T ⟶ Y` in the sieve: an affine scheme, faithfully flat over `T`, whose map to
`Y` is in the sieve. -/
def HasChart (R : Sieve Y) {T : Scheme.{u}} (f : T ⟶ Y) : Prop :=
  ∃ (W : Scheme.{u}) (π : W ⟶ T), IsAffine W ∧ Flat π ∧ Surjective π ∧ QuasiCompact π ∧ R (π ≫ f)

variable {p}

/-- The map of a solution depends on the map to the base only through its value. -/
theorem Solution.map_congr {T : Scheme.{u}} {f : T ⟶ Y} (S : Solution p f)
    {i : R.arrows.category} {g g' : i.obj.left ⟶ T} (hgg' : g = g') (h : g ≫ f = i.obj.hom)
    (h' : g' ≫ f = i.obj.hom) : S.map i g h = S.map i g' h' := by
  subst hgg'
  rfl

set_option backward.isDefEq.respectTransparency.types false in
/-- Morphisms out of a solution over a chart are the compatible families. -/
theorem Solution.existsUnique_desc (hp : p.Equifibered) {T : Scheme.{u}} {f : T ⟶ Y}
    (S : Solution p f) (hf : HasChart R f) {Z : Scheme.{u}}
    (k : ∀ (i : R.arrows.category) (g : i.obj.left ⟶ T), g ≫ f = i.obj.hom → (F.obj i ⟶ Z))
    (hk : ∀ {i j : R.arrows.category} (a : i ⟶ j) (g : j.obj.left ⟶ T) (h : g ≫ f = j.obj.hom),
      F.map a ≫ k j g h =
        k i (a.hom.left ≫ g) ((Category.assoc _ _ _).trans (by rw [h]; exact Over.w a.hom))) :
    ∃! n : S.tot ⟶ Z, ∀ i g h, S.map i g h ≫ n = k i g h := by
  obtain ⟨W, π, -, hπ₁, hπ₂, hπ₃, hW⟩ := hf
  have k_congr : ∀ {i : R.arrows.category} {g g' : i.obj.left ⟶ T} (_ : g = g')
      (h : g ≫ f = i.obj.hom) (h' : g' ≫ f = i.obj.hom), k i g h = k i g' h' := by
    intro i g g' e h h'
    subst e
    rfl
  let w : R.arrows.category := obj (π ≫ f) hW
  let w₂ : R.arrows.category := obj (pullback.fst π π ≫ π ≫ f) (R.downward_closed hW _)
  let e₀ : w₂ ⟶ w := homMk (pullback.fst π π) rfl
  let e₁ : w₂ ⟶ w := homMk (pullback.snd π π) (pullback.condition_assoc f).symm
  obtain ⟨n, hn, hn'⟩ := existsUnique_desc_of_flat_surjective (S.isPullback w π rfl)
    (IsPullback.of_hasPullback π π) (isPullback_component hp e₀) (component_naturality p e₁)
    (by rw [S.map_comp e₀, S.map_comp e₁]; exact S.map_congr pullback.condition _ _)
    (k w π rfl) (by rw [hk e₀, hk e₁]; exact k_congr pullback.condition _ _)
  refine ⟨n, fun i g h ↦ ?_, fun n' h' ↦ hn' n' (h' w π rfl)⟩
  let i' : R.arrows.category := obj (pullback.fst g π ≫ i.obj.hom)
    (R.downward_closed i.property _)
  let a : i' ⟶ i := homMk (pullback.fst g π) rfl
  let b : i' ⟶ w := homMk (pullback.snd g π) (by
    change _ ≫ π ≫ f = _ ≫ _
    rw [← pullback.condition_assoc, h])
  refine hom_ext_of_flat_surjective (π := pullback.fst g π) (isPullback_component hp a) ?_
  rw [← Category.assoc, S.map_comp a, hk a]
  refine (congrArg (· ≫ n) ((S.map_congr ?_ _ _).trans (S.map_comp b π rfl).symm)).trans ?_
  · exact pullback.condition
  rw [Category.assoc, hn, hk b]
  exact k_congr pullback.condition.symm _ _

set_option backward.isDefEq.respectTransparency.types false in
/-- Descent data have a solution over an affine scheme with a chart. -/
theorem exists_solution_of_hasChart (hp : p.Equifibered) [∀ i, IsAffineHom (component p i)]
    {T : Scheme.{u}} [IsAffine T] {f : T ⟶ Y} (hf : HasChart R f) : Nonempty (Solution p f) := by
  obtain ⟨W, π, hWa, hπ₁, hπ₂, hπ₃, hW⟩ := hf
  let w : R.arrows.category := obj (π ≫ f) hW
  let w₂ : R.arrows.category := obj (pullback.fst π π ≫ π ≫ f) (R.downward_closed hW _)
  let e₀ : w₂ ⟶ w := homMk (pullback.fst π π) rfl
  let e₁ : w₂ ⟶ w := homMk (pullback.snd π π) (pullback.condition_assoc f).symm
  have : IsAffine w.obj.left := hWa
  have : IsAffine (F.obj w) := isAffine_of_isAffineHom (component p w)
  -- the transport of the data to `W ×[T] X`
  have hX₂ : IsPullback (component p w₂ ≫ pullback.fst π π) (F.map e₁) π (component p w ≫ π) :=
    (isPullback_component hp e₁).flip.paste_horiz (IsPullback.of_hasPullback π π).flip.flip
  let q : pullback π (component p w ≫ π) ⟶ F.obj w := hX₂.isoPullback.inv ≫ F.map e₀
  have hproj : q ≫ component p w = pullback.fst _ _ := by
    rw [Category.assoc, component_naturality p e₀]
    exact hX₂.isoPullback_inv_fst
  have hq : ∀ {z : R.arrows.category} (a c : z ⟶ w) (s : z.obj.left ⟶ F.obj z)
      (_ : s ≫ component p z = 𝟙 _) (wx : z.obj.left ⟶ pullback π (component p w ≫ π)),
      wx ≫ pullback.fst _ _ = a.hom.left → wx ≫ pullback.snd _ _ = s ≫ F.map c →
      wx ≫ q = s ≫ F.map a := by
    intro z a c s hs wx h₀ h₁
    have hac : a.hom.left ≫ π = c.hom.left ≫ π := by
      have := congrArg (wx ≫ ·) (pullback.condition (f := π) (g := component p w ≫ π))
      rw [← Category.assoc, h₀, ← Category.assoc wx, h₁, Category.assoc,
        component_naturality_assoc, reassoc_of% hs] at this
      exact this
    let t : z ⟶ w₂ := homMk (pullback.lift a.hom.left c.hom.left hac) (by
      change pullback.lift _ _ _ ≫ pullback.fst π π ≫ π ≫ f = _
      rw [pullback.lift_fst_assoc]
      exact Over.w a.hom)
    have ta : t ≫ e₀ = a := hom_ext (pullback.lift_fst _ _ _)
    have tc : t ≫ e₁ = c := hom_ext (pullback.lift_snd _ _ _)
    have hwx : wx = (s ≫ F.map t) ≫ hX₂.isoPullback.hom := by
      refine pullback.hom_ext ?_ ?_
      · rw [Category.assoc, hX₂.isoPullback_hom_fst, h₀, Category.assoc,
          component_naturality_assoc, reassoc_of% hs]
        exact (pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, hX₂.isoPullback_hom_snd, h₁, Category.assoc, ← F.map_comp, tc]
    rw [hwx, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, ← F.map_comp, ta]
  have hsec : ∀ {z : R.arrows.category} (c : z ⟶ w) (x : z.obj.left ⟶ F.obj w),
      x ≫ component p w = c.hom.left → ∃ s, s ≫ component p z = 𝟙 _ ∧ s ≫ F.map c = x :=
    fun c x hx ↦
    ⟨(isPullback_component hp c).lift x (𝟙 _) (hx.trans (Category.id_comp _).symm),
      (isPullback_component hp c).lift_snd _ _ _,
      (isPullback_component hp c).lift_fst _ _ _⟩
  have hunit : pullback.lift (component p w) (𝟙 _) (Category.id_comp _).symm ≫ q = 𝟙 (F.obj w) := by
    let z : R.arrows.category := obj (component p w ≫ π ≫ f) (R.downward_closed hW _)
    let a : z ⟶ w := homMk (component p w) rfl
    obtain ⟨s, hs, hs'⟩ := hsec a (𝟙 (F.obj w)) (Category.id_comp _)
    exact (hq a a s hs _ (pullback.lift_fst _ _ _)
      ((pullback.lift_snd _ _ _).trans hs'.symm)).trans hs'
  have htrans : ∀ {Z : Scheme.{u}} (w' : Z ⟶ W) (wx : Z ⟶ pullback π (component p w ≫ π))
      (h : w' ≫ π = (wx ≫ q) ≫ component p w ≫ π)
      (h' : w' ≫ π = (wx ≫ pullback.snd _ _) ≫ component p w ≫ π),
      pullback.lift w' (wx ≫ q) h ≫ q = pullback.lift w' (wx ≫ pullback.snd _ _) h' ≫ q := by
    intro Z w' wx h h'
    let z : R.arrows.category := obj (w' ≫ π ≫ f) (R.downward_closed hW _)
    have h' : w' ≫ π ≫ f = (wx ≫ pullback.snd _ _ ≫ component p w) ≫ π ≫ f := by
      simpa using congrArg (· ≫ f) h'
    let c : z ⟶ w := homMk (wx ≫ pullback.snd _ _ ≫ component p w) h'.symm
    let a : z ⟶ w := homMk w' rfl
    let b : z ⟶ w := homMk (wx ≫ pullback.fst _ _) (by
      change _ ≫ π ≫ f = w' ≫ π ≫ f
      rw [h', Category.assoc, pullback.condition_assoc]
      simp)
    obtain ⟨s, hs, hs'⟩ := hsec c (wx ≫ pullback.snd _ _) (Category.assoc _ _ _)
    exact (hq a b s hs _ (pullback.lift_fst _ _ _)
      ((pullback.lift_snd _ _ _).trans (hq b c s hs wx rfl hs'.symm))).trans
      (hq a c s hs _ (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans hs'.symm)).symm
  obtain ⟨X₀, p₀, c, _, hc, hqc⟩ := exists_isPullback_of_transport (W := W) (π := π)
    (component p w) q hproj hunit htrans
  have hdc : F.map e₀ ≫ c = F.map e₁ ≫ c := by
    have := congrArg (hX₂.isoPullback.hom ≫ ·) hqc
    simpa only [q, Category.assoc, Iso.hom_inv_id_assoc, hX₂.isoPullback_hom_snd_assoc] using this
  -- the map from each member
  have key : ∀ (i : R.arrows.category) (g : i.obj.left ⟶ T), g ≫ f = i.obj.hom →
      ∃ m : F.obj i ⟶ X₀, IsPullback m (component p i) p₀ g ∧
        ∀ (i' : R.arrows.category) (a : i' ⟶ i) (b : i' ⟶ w),
          a.hom.left ≫ g = b.hom.left ≫ π → F.map a ≫ m = F.map b ≫ c := by
    intro i g h
    let i' : R.arrows.category := obj (pullback.fst g π ≫ i.obj.hom)
      (R.downward_closed i.property _)
    let a : i' ⟶ i := homMk (pullback.fst g π) rfl
    let b : i' ⟶ w := homMk (pullback.snd g π) (by
      change _ ≫ π ≫ f = _ ≫ _
      rw [← pullback.condition_assoc, h])
    have hagree : ∀ {z : R.arrows.category} (u v : z ⟶ w),
        u.hom.left ≫ π = v.hom.left ≫ π → F.map u ≫ c = F.map v ≫ c := fun {z} u v huv ↦ by
      let t : z ⟶ w₂ := homMk (pullback.lift u.hom.left v.hom.left huv) (by
        change pullback.lift _ _ _ ≫ pullback.fst π π ≫ π ≫ f = _
        rw [pullback.lift_fst_assoc]
        exact Over.w u.hom)
      rw [← show t ≫ e₀ = u from hom_ext (pullback.lift_fst _ _ _),
        ← show t ≫ e₁ = v from hom_ext (pullback.lift_snd _ _ _), F.map_comp, F.map_comp,
        Category.assoc, Category.assoc, hdc]
    let k : R.arrows.category := obj (pullback.fst (pullback.fst g π) (pullback.fst g π) ≫
      i'.obj.hom) (R.downward_closed i'.property _)
    let d₀ : k ⟶ i' := homMk (pullback.fst _ _) rfl
    let d₁ : k ⟶ i' := homMk (pullback.snd _ _)
      (pullback.condition_assoc i.obj.hom).symm
    have ha : IsPullback (F.map a) (component p i') (component p i) (pullback.fst g π) :=
      isPullback_component hp a
    obtain ⟨m, hm, -⟩ := existsUnique_desc_of_flat_surjective ha
      (IsPullback.of_hasPullback (pullback.fst g π) (pullback.fst g π))
      (isPullback_component hp d₀) (component_naturality p d₁)
      (by rw [← F.map_comp, ← F.map_comp]
          exact congrArg F.map (hom_ext pullback.condition))
      (F.map b ≫ c) (by
        rw [← F.map_comp_assoc, ← F.map_comp_assoc]
        refine hagree _ _ ?_
        change (pullback.fst _ _ ≫ pullback.snd g π) ≫ π =
          (pullback.snd _ _ ≫ pullback.snd g π) ≫ π
        simp only [Category.assoc, ← pullback.condition (f := g) (g := π)]
        rw [pullback.condition_assoc])
    have hb : IsPullback (F.map a ≫ m) (component p i') p₀ (pullback.fst g π ≫ g) := by
      rw [hm, pullback.condition]
      exact (isPullback_component hp b).paste_horiz hc
    have hw : m ≫ p₀ = component p i ≫ g := hom_ext_of_flat_surjective ha (by
      rw [← Category.assoc, hb.w, ← Category.assoc, ← Category.assoc, ha.w])
    refine ⟨m, isPullback_of_flat_surjective hw ha hb, fun z u v huv ↦ ?_⟩
    let z' : R.arrows.category := obj (pullback.fst u.hom.left (pullback.fst g π) ≫ z.obj.hom)
      (R.downward_closed z.property _)
    let u' : z' ⟶ z := homMk (pullback.fst u.hom.left (pullback.fst g π)) rfl
    let u'' : z' ⟶ i' := homMk (pullback.snd u.hom.left (pullback.fst g π)) (by
      change pullback.snd _ _ ≫ pullback.fst g π ≫ i.obj.hom = _ ≫ _
      rw [← pullback.condition_assoc, show u.hom.left ≫ i.obj.hom = _ from Over.w u.hom])
    have hu : u' ≫ u = u'' ≫ a := hom_ext pullback.condition
    refine hom_ext_of_flat_surjective (π := pullback.fst u.hom.left (pullback.fst g π))
      (isPullback_component hp u') ?_
    rw [← F.map_comp_assoc, hu, F.map_comp_assoc, hm, ← F.map_comp_assoc, ← F.map_comp_assoc]
    refine hagree _ _ ?_
    change (pullback.snd _ _ ≫ pullback.snd g π) ≫ π = (pullback.fst _ _ ≫ v.hom.left) ≫ π
    rw [Category.assoc, ← pullback.condition, ← pullback.condition_assoc, Category.assoc, huv]
  choose m hm hm' using key
  refine ⟨⟨X₀, p₀, inferInstance, m, fun {i j} u g h ↦ ?_, hm⟩⟩
  let i' : R.arrows.category := obj (pullback.fst (u.hom.left ≫ g) π ≫ i.obj.hom)
    (R.downward_closed i.property _)
  let a : i' ⟶ i := homMk (pullback.fst (u.hom.left ≫ g) π) rfl
  let b : i' ⟶ w := homMk (pullback.snd (u.hom.left ≫ g) π) (by
    change _ ≫ π ≫ f = _ ≫ _
    rw [← pullback.condition_assoc, Category.assoc, h]
    exact congrArg _ (Over.w u.hom))
  refine hom_ext_of_flat_surjective (π := pullback.fst (u.hom.left ≫ g) π)
    (isPullback_component hp a) ?_
  rw [← F.map_comp_assoc, hm' j g h i' (a ≫ u) b, hm' i _ _ i' a b pullback.condition]
  exact (Category.assoc _ _ _).trans pullback.condition

end AlgebraicGeometry.SieveDescent
