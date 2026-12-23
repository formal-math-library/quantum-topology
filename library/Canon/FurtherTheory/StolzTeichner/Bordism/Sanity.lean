/-
Tests for super Euclidean bordisms.
-/
import Canon.FurtherTheory.StolzTeichner.Bordism
import Canon.Lemmas.FurtherTheory.StolzTeichner.ClosedLines
import Canon.Lemmas.FurtherTheory.StolzTeichner.CollarPullback
import Canon.Lemmas.FurtherTheory.StolzTeichner.CutTorus
import Canon.Lemmas.FurtherTheory.StolzTeichner.ExchangedSides
import Canon.Lemmas.FurtherTheory.StolzTeichner.GluedBordism
import Canon.Lemmas.FurtherTheory.StolzTeichner.LocalIsometry
import Canon.Lemmas.FurtherTheory.StolzTeichner.MapGroupoid
import Canon.Lemmas.FurtherTheory.StolzTeichner.Rigidity
import Canon.Lemmas.FurtherTheory.StolzTeichner.SubBordism
import Canon.Lemmas.FurtherNotions.StolzTeichner.CircleMaps

/-!
# Tests for super Euclidean bordisms

On the cylinder `ℤ\𝔼^{2|1}` the line `z = z̄` is the core of a collar, the circle of length one, and
there is no other core; on the plane there is none.  The cylinder between two circles at the
distance `τ` is a bordism for `τ` in the closed upper half plane, and gluing adds the distances.
-/

namespace FurtherTheory.BordismTests

open CSManifold SuperCylinder TopologicalSpace Set
open scoped ContDiff Topology

variable {p q : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))} {τ τ' σ : EuclideanSpace ℝ (Fin p) → ℂ}
  {S' S : CSManifold.{0}}

section Collar

/-- There are collars with a nonempty core. -/
theorem exists_core_nonempty : ∃ Y : Collar (superDomain 0 0 ⊤), Nonempty Y.core.space :=
  ⟨circle ⊤ 0, ⟨⟨cover (⟨0, trivial⟩, 0), cylinderHeight_cover _⟩⟩⟩

/-- The core of a collar over a point has dimension `1|1`. -/
theorem dim_core (Y : Collar (superDomain 0 0 ⊤)) : Y.core.evenDim = 1 ∧ Y.core.oddDim = 1 :=
  ⟨Y.evenDim_core, Y.oddDim_core⟩

/-- Near its points the core of a collar consists of the points at which `z` is real. -/
theorem mem_core_iff (Y : Collar S) {c : PlaneChart Y.total} (hc : c ∈ Y.atlas) {y : Y.core.space}
    (hy : Y.incl y ∈ c.domain) : ∃ W : Opens Y.total.space, Y.incl y ∈ W ∧ ∀ x ∈ W,
      x ∈ range Y.incl ↔ ∃ r : ℝ, Y.total.HasValue c.coords.z x r :=
  Y.exists_mem_core_iff hc ⟨y, rfl⟩ hy

/-- The morphisms to the core are the morphisms to the surfaces that have their values in it and
under which `z` and `z̄` have the same pullback. -/
theorem existsUnique_core_hom (Y : Collar S) {K : CSManifold.{0}} {i : CSManifold.Hom K Y.total}
    (hi : range i ⊆ range Y.incl) (hz : ∀ c ∈ Y.atlas,
      i.pullback c.domain c.coords.z = i.pullback c.domain c.coords.zbar) :
    ∃! g : CSManifold.Hom K Y.core, Y.incl.comp g = i :=
  Y.existsUnique_comp_eq (fun t => hi ⟨t, rfl⟩) fun t =>
    have ⟨c, hc, hy⟩ := Y.exists_chart (i t)
    ⟨c, hc, hy, (map_sub (i.pullback c.domain).toAlgHom _ _).trans (sub_eq_zero.2 (hz c hc))⟩

/-- The core of a collar over a point is compact. -/
theorem compactSpace_core (Y : Collar (superDomain 0 0 ⊤)) : CompactSpace Y.core.space := by
  have : Subsingleton (superDomain 0 0 ⊤).space :=
    inferInstanceAs (Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  have h := Y.isProperMap_core.isCompact_preimage (isCompact_univ_iff.2 inferInstance)
  rw [preimage_univ] at h
  exact isCompact_univ_iff.1 h

/-- A core that is not empty has two sides. -/
theorem nonempty_sides (Y : Collar S) [Nonempty Y.core.space] :
    (Y.plus : Set Y.total.space).Nonempty ∧ (Y.minus : Set Y.total.space).Nonempty :=
  have h := Y.core_subset_closure ⟨Classical.arbitrary _, rfl⟩
  ⟨closure_nonempty_iff.1 ⟨_, h.1⟩, closure_nonempty_iff.1 ⟨_, h.2⟩⟩

/-- On an open piece of the plane there is no collar with a nonempty core. -/
theorem isEmpty_core (D : Opens (EuclideanSpace ℝ (Fin 0) × ℂ)) (Y : Collar (superDomain 0 0 ⊤))
    (h : Y.toEuclideanFamily = planeFamily (V := ⊤) 0 (D := D) fun _ _ => trivial) :
    IsEmpty Y.core.space := by
  have hY : IsCompact (range Y.incl) :=
    have := compactSpace_core Y
    isCompact_range Y.incl.toContinuousMap.continuous
  have h' := fun c hc y hy => Y.exists_mem_core_iff (c := c) (y := y) hc hy
  have h₀ (h : range Y.incl = ∅) : IsEmpty Y.core.space := range_eq_empty_iff.1 h
  obtain ⟨E, core, incl, h₁, h₂, h₃, h₄, h₅, plus, minus, h₆, h₇, h₈⟩ := Y
  subst h
  exact h₀ (eq_empty_of_isCompact hY fun y hy => h' _ rfl y hy y.2)

/-- A nonempty core on the cylinder `ℤ\𝔼^{2|1}` is the whole circle `z = z̄`. -/
theorem mem_core_cylinder_iff (Y : Collar (superDomain 0 0 ⊤))
    (h : Y.toEuclideanFamily = cylinderFamily ⊤ 0) [Nonempty Y.core.space] {c : PlaneChart Y.total}
    (hc : c ∈ Y.atlas) {x : Y.total.space} (hx : x ∈ c.domain) :
    x ∈ range Y.incl ↔ ∃ r : ℝ, Y.total.HasValue c.coords.z x r := by
  have hK : IsClosed (range Y.incl) :=
    isOpen_compl_iff.1 (Y.compl_core ▸ Y.plus.2.union Y.minus.2)
  have h' := fun c hc y hy => Y.exists_mem_core_iff (c := c) (y := y) hc hy
  have hne := range_nonempty Y.incl
  generalize range Y.incl = K at hK h' hne ⊢
  obtain ⟨E, _, _, _, _, _, _, _, _, _, _, _, _⟩ := Y
  subst h
  obtain ⟨a, rfl⟩ := hc
  replace h' := fun a => h' _ (mem_range_self a)
  obtain ⟨y, hy⟩ := hne
  refine (⟨fun hx' => ?_, fun hx' => mem_of_isClosed hK h' hx' (Subsingleton.elim (α :=
    (⊤ : Opens (EuclideanSpace ℝ (Fin 0)))) _ _) hy⟩ : _ ↔ cylinderHeight _ = 0).trans
    (height_eq_zero_iff 0 a hx)
  obtain ⟨W, hxW, hW⟩ := h' a x hx' hx
  exact (height_eq_zero_iff 0 a hx).2 ((hW x hxW).1 hx')

/-- The morphism `κ`, defined near the core, represents the map of collars `φ`. -/
def Represents {f : CSManifold.Hom S' S} {Y' : Collar S'} {Y : Collar S}
    (κ : LocalHom Y'.total Y.total) (φ : Collar.Map f Y' Y) : Prop :=
  ∃ h, φ.germ = Quot.mk _ ⟨κ, h⟩

/-- Two morphisms represent the same map of collars if and only if they agree near the core. -/
theorem map_eq_iff {f : CSManifold.Hom S' S} {Y' : Collar S'} {Y : Collar S}
    {φ ψ : Collar.Map f Y' Y} {κ κ' : LocalHom Y'.total Y.total} (h : Represents κ φ)
    (h' : Represents κ' ψ) : φ = ψ ↔ κ.AgreeNear (range Y'.incl) κ' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  exact Collar.Map.ext_iff.trans ((iff_of_eq (congrArg₂ (· = ·) h h')).trans Germ.mk_eq_mk_iff)

/-- Near the core every morphism that represents a map of collars preserves the positive and the
negative side. -/
theorem exists_image_subset {f : CSManifold.Hom S' S} {Y' : Collar S'} {Y : Collar S}
    {φ : Collar.Map f Y' Y} {κ : LocalHom Y'.total Y.total} (h : Represents κ φ) :
    ∃ U : Opens Y'.total.space, range Y'.incl ⊆ U ∧ κ.image (U ∩ Y'.plus) ⊆ Y.plus ∧
      κ.image (U ∩ Y'.minus) ⊆ Y.minus := by
  obtain ⟨_, h⟩ := h
  obtain ⟨χ, e, -, -, hp, hm⟩ := φ.exists_isMap
  obtain ⟨U, h₁, h₂, hU, hφ⟩ := Germ.mk_eq_mk_iff.1 (h.symm.trans e)
  have key : ∀ A : Set Y'.total.space, κ.image (U ∩ A) ⊆ χ.1.image A := by
    rintro A _ ⟨x, hx, rfl⟩
    exact ⟨⟨x.1, h₂ hx.1⟩, hx.2,
      (congrArg (fun k : CSManifold.Hom (Y'.total.sub U) Y.total => k ⟨x.1, hx.1⟩) hφ).symm⟩
  exact ⟨U, hU, (key _).trans hp, (key _).trans hm⟩

/-- A morphism that represents a map of collars restricts to a morphism of the cores, not only to a
map of their points. -/
theorem exists_core_hom {f : CSManifold.Hom S' S} {Y' : Collar S'} {Y : Collar S}
    {φ : Collar.Map f Y' Y} {κ : LocalHom Y'.total Y.total} (h : Represents κ φ) :
    ∃ (hκ : ∀ y, Y'.incl y ∈ κ.domain) (g : CSManifold.Hom Y'.core Y.core),
      κ.map.comp (Y'.incl.lift hκ) = Y.incl.comp g := by
  obtain ⟨h', h⟩ := h
  obtain ⟨χ, e, -, ⟨hχ, g, hg⟩, -⟩ := φ.exists_isMap
  obtain ⟨U, h₁, h₂, hU, hφ⟩ := Germ.mk_eq_mk_iff.1 (h.symm.trans e)
  refine ⟨fun y => h'.1 ⟨y, rfl⟩, g, ?_⟩
  have hy : ∀ y, Y'.incl y ∈ U := fun y => hU ⟨y, rfl⟩
  rw [← hg, ← inclusion_comp_lift Y'.incl h₁ hy, ← inclusion_comp_lift Y'.incl h₂ hy,
    ← Hom.comp_assoc, ← Hom.comp_assoc]
  exact congrArg (Hom.comp · _) hφ

/-- The identity and the flip of a collar agree at the points of the core but are different. -/
theorem flip_ne_id (Y : Collar S) [Nonempty Y.core.space] :
    Y.flip.germ.toFun = (Collar.Map.id Y).germ.toFun ∧ Y.flip.germ ≠ (Collar.Map.id Y).germ := by
  refine ⟨rfl, fun h => ?_⟩
  obtain ⟨U, hU, hU', hY, e⟩ := Germ.mk_eq_mk_iff.1 h
  obtain ⟨y⟩ := ‹Nonempty Y.core.space›
  obtain ⟨c, hc, hy⟩ := Y.exists_chart (Y.incl y)
  have e₁ : Y.total.flip.comp (Y.total.incl U) = Y.total.incl U :=
    (congrArg Y.total.flip.comp (incl_comp_inclusion hU)).symm.trans
      (e.trans (incl_comp_inclusion hU'))
  have e₂ := (Hom.pullback_congr e₁ c.domain c.coords.θ).trans
    ((Y.total.sub U).restrict_refl _ _)
  have e₃ : (Y.total.incl U).pullback c.domain c.coords.θ = 0 := eq_zero_of_eq_neg (e₂.symm.trans
    ((congrArg ((Y.total.incl U).pullback c.domain) c.coords.parity_θ).trans
      (map_neg ((Y.total.incl U).pullback c.domain).toAlgHom _)))
  exact (Y.isOpenEmbedding c hc).restrict_ne_zero (image_subset_iff.2 subset_rfl)
    (W := subImage (Opens.comap (Y.total.incl U).toContinuousMap c.domain))
    ⟨⟨_, hY ⟨y, rfl⟩⟩, hy, rfl⟩ e₃

/-- The translations of the cylinder that are maps of the circle are those by real numbers. -/
theorem exists_map_translate_iff (hτ : ContDiffOn ℝ ∞ τ V) :
    (∃ φ : Collar.Map (.id _) (circle V q) (circle V q),
      ∀ y, (φ.germ.toFun y).1 = translate q hτ y.1) ↔ ∀ s ∈ V, (τ s).im = 0 := by
  refine ⟨fun ⟨φ, hφ⟩ s hs => ?_, fun h => ⟨rotation q hτ h, fun _ => toFun_mk_ofHom _ _ _⟩⟩
  let y : range (circle V q).incl :=
    ⟨cover (⟨s, hs⟩, 0), (range_incl_circle V q).symm.subset (cylinderHeight_cover _)⟩
  have h : cylinderHeight (translate q hτ (cover (⟨s, hs⟩, 0))) = 0 :=
    (congrArg cylinderHeight (hφ y)).symm.trans ((range_incl_circle V q).subset (φ.germ.toFun y).2)
  rwa [height_translate, param_cover, cylinderHeight_cover, Complex.zero_im, add_zero] at h

/-- Every map from the circle to itself is a rotation of the circle over each parameter. -/
theorem exists_eq_add (φ : Collar.Map (.id _) (circle V q) (circle V q)) (s : V) : ∃ a : ℝ,
    ∀ x : ℝ, (φ.germ.toFun ⟨_, cover_mem_circle s x⟩).1 = cover (s, ((a + x : ℝ) : ℂ)) :=
  FurtherNotions.exists_rotation φ s

/-- Every map from the circle to the circle with its two sides exchanged is a reflection of the
circle over each parameter.  So the identity of the cylinder is no such map. -/
theorem exists_eq_sub (φ : Collar.Map (.id _) (circle V q) (FurtherNotions.exchange (circle V q)))
    (s : V) : ∃ a : ℝ, ∀ x : ℝ,
      (φ.germ.toFun ⟨_, cover_mem_circle s x⟩).1 = cover (s, ((a - x : ℝ) : ℂ)) :=
  FurtherNotions.exists_reflection φ s

/-- Rotations of the circle are equal if and only if they differ by integers. -/
theorem rotation_eq_iff (hτ : ContDiffOn ℝ ∞ τ V) (hτ' : ContDiffOn ℝ ∞ τ' V)
    (h : ∀ s ∈ V, (τ s).im = 0) (h' : ∀ s ∈ V, (τ' s).im = 0) :
    rotation q hτ h = rotation q hτ' h' ↔ ∀ s ∈ V, ∃ n : ℤ, τ s = τ' s + n := by
  refine ⟨fun e s hs => wind_eq_iff.1 ?_, fun hn => Collar.Map.ext (Quot.sound ?_)⟩
  · let y : range (circle V q).incl :=
      ⟨cover (⟨s, hs⟩, 0), (range_incl_circle V q).symm.subset (cylinderHeight_cover _)⟩
    have e' : translate q hτ (cover (⟨s, hs⟩, 0)) = translate q hτ' (cover (⟨s, hs⟩, 0)) :=
      (toFun_mk_ofHom _ _ y).symm.trans ((congrArg (fun φ : Collar.Map _ _ _ =>
        (φ.germ.toFun y).1) e).trans (toFun_mk_ofHom _ _ y))
    rw [translate_cover, translate_cover] at e'
    simpa only [add_zero] using (cover_eq_iff.1 e').2
  · have e := translate_congr (q := q) hτ' hτ hn
    exact ⟨⊤, le_rfl, le_rfl, fun _ _ => trivial, congrArg (fun f : Hom _ _ =>
      (f.comp (CSManifold.incl _ ⊤)).comp (CSManifold.inclusion _ le_rfl)) e⟩

/-- The collars are fibred over the parameter spaces: over every morphism `f` of parameter spaces
there is a fibrewise invertible map to a given collar, and every map over a composite `f ∘ g` is its
composite with exactly one map over `g`. -/
theorem exists_pullback (f : CSManifold.Hom S' S) (Y : Collar S) :
    ∃ (Y' : Collar S') (φ : Collar.Map f Y' Y), φ.IsFibrewise ∧
      ∀ (S'' : CSManifold.{0}) (g : CSManifold.Hom S'' S') (Y'' : Collar S'')
        (ψ : Collar.Map (f.comp g) Y'' Y), ∃! χ : Collar.Map g Y'' Y', φ.comp χ = ψ :=
  Y.exists_pullback f

/-- A map of collars is onto the core only if the morphism of parameter spaces reaches all
parameters of the core. -/
theorem range_subset_of_surjective {f : CSManifold.Hom S' S} {Y' : Collar S'} {Y : Collar S}
    (φ : Collar.Map f Y' Y) (h : Function.Surjective φ.germ.toFun) :
    range (Y.proj.comp Y.incl) ⊆ range f := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := h ⟨Y.incl y, y, rfl⟩
  exact ⟨Y'.proj x, (φ.proj_toFun x).symm.trans (congrArg (fun z => Y.proj z.1) hx)⟩

/-- Over one parameter space the fibrewise invertible maps of collars are the germs of isometries
from one neighbourhood of the core onto another that send the core onto the core and each side onto
the side of the same name. -/
theorem isFibrewise_iff_exists_onto {Y' Y : Collar S} (φ : Collar.Map (.id S) Y' Y) :
    φ.IsFibrewise ↔ ∃ (κ : LocalHom Y'.total Y.total) (V : Opens Y.total.space), Represents κ φ ∧
      EuclideanFamily.IsIsometry (.id S) Y'.toEuclideanFamily Y.toEuclideanFamily κ ∧
      Function.Injective κ.map ∧ range κ.map = V ∧ κ.image (range Y'.incl) = range Y.incl ∧
      κ.image Y'.plus = (V : Set _) ∩ Y.plus ∧ κ.image Y'.minus = (V : Set _) ∩ Y.minus := by
  refine (Germ.isFibrewise_iff φ.proj_toFun).trans ⟨fun h => ?_, ?_⟩
  · obtain ⟨ψ, -, h'⟩ := φ.exists_inverse h
    obtain ⟨χ, e, hχ⟩ := φ.exists_isMap
    obtain ⟨τ, e', -⟩ := ψ.exists_isMap
    have h' : ψ.germ.comp φ.germ = .id _ := congrArg Collar.Map.germ h'
    rw [e, e'] at h'
    obtain ⟨U, h₁, h₂, hU, hτχ⟩ := Germ.mk_eq_mk_iff.1 h'
    have hUχ : U ≤ χ.1.domain := fun x hx => (LocalHom.mem_domain_comp.1 (h₁ hx)).1
    let κ : LocalHom Y'.total Y.total := ⟨U, χ.1.map.comp (Y'.total.inclusion hUχ)⟩
    have hκ : EuclideanFamily.IsIsometry (.id S) Y'.toEuclideanFamily Y.toEuclideanFamily κ :=
      ⟨hχ.1.restrict hUχ, rfl⟩
    have hκχ {A : Set Y'.total.space} {B : Set Y.total.space} (h : χ.1.image A ⊆ B) {x : U}
        (hx : x.1 ∈ A) : κ.map x ∈ B := h ⟨⟨x.1, hUχ x.2⟩, hx, rfl⟩
    have hc {x : U} := hκχ (x := x) χ.2.2
    have hp {x : U} := hκχ (x := x) hχ.2.2.1
    have hm {x : U} := hκχ (x := x) hχ.2.2.2
    have hY (x : U) : x.1 ∈ range Y'.incl ∨ x.1 ∈ Y'.plus ∨ x.1 ∈ Y'.minus :=
      or_iff_not_imp_left.2 fun h => Y'.compl_core.subset h
    refine ⟨κ, ⟨range κ.map, hκ.isOpenMap.isOpen_range⟩, ⟨⟨hU, ?_⟩, e.trans (Quot.sound
      ⟨U, hUχ, le_rfl, hU, ?_⟩)⟩, hκ, fun x y hxy => ?_, rfl, ?_, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hc hx
    · exact (congrArg χ.1.map.comp (inclusion_comp_inclusion le_rfl hUχ)).symm
    · have k (x : U) : τ.1.map ⟨κ.map x, (LocalHom.mem_domain_comp.1 (h₁ x.2)).2⟩ = x.1 :=
        congrArg (fun k : Hom (Y'.total.sub U) Y'.total => k x) hτχ
      exact Subtype.ext ((k x).symm.trans ((congrArg τ.1.map (Subtype.ext hxy)).trans (k y)))
    · refine Subset.antisymm (fun y ⟨x, hx, e⟩ => e ▸ hc hx) fun y hy => ?_
      obtain ⟨x, hx⟩ := h.2 ⟨y, hy⟩
      rw [e] at hx
      exact ⟨⟨x.1, hU x.2⟩, x.2, congrArg Subtype.val hx⟩
    · refine Subset.antisymm (fun y ⟨x, hx, e⟩ => ⟨⟨x, e⟩, e ▸ hp hx⟩) ?_
      rintro _ ⟨⟨x, rfl⟩, hy⟩
      obtain h | h | h := hY x
      · exact (disjoint_left.1 Y.disjoint_plus_core hy (hc h)).elim
      · exact ⟨x, h, rfl⟩
      · exact (disjoint_left.1 Y.disjoint_sides hy (hm h)).elim
    · refine Subset.antisymm (fun y ⟨x, hx, e⟩ => ⟨⟨x, e⟩, e ▸ hm hx⟩) ?_
      rintro _ ⟨⟨x, rfl⟩, hy⟩
      obtain h | h | h := hY x
      · exact (Y.compl_core.superset (.inr hy) (hc h)).elim
      · exact (disjoint_left.1 Y.disjoint_sides (hp h) hy).elim
      · exact ⟨x, h, rfl⟩
  · rintro ⟨κ, V, ⟨h, e⟩, -, hi, -, hc, -⟩
    rw [e]
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · exact Subtype.ext (congrArg (fun z => z.1) (hi (congrArg Subtype.val hxy)))
    · obtain ⟨x, hx, hy⟩ := hc.superset y.2
      exact ⟨⟨x.1, hx⟩, Subtype.ext hy⟩

/-- A collar is isomorphic to every neighbourhood of its core. -/
theorem exists_sub_collar (Y : Collar S) {U : Opens Y.total.space} (h : range Y.incl ⊆ U) :
    ∃ (Y' : Collar S) (φ : Collar.Map (.id S) Y' Y) (ψ : Collar.Map (.id S) Y Y'),
      Y'.toEuclideanFamily = Y.toEuclideanFamily.sub U ∧ φ.germ.comp ψ.germ = .id _ ∧
        ψ.germ.comp φ.germ = .id _ :=
  ⟨Y.sub h, Y.subIncl h, Y.toSub h, rfl, Y.subIncl_comp_toSub h, Y.toSub_comp_subIncl h⟩

end Collar

section Bordism

/-- The core of a bordism over a point is compact. -/
theorem isCompact_core {Y₀ Y₁ : Collar (superDomain 0 0 ⊤)} (B : Bordism Y₀ Y₁) :
    IsCompact B.core := by
  have : Subsingleton (superDomain 0 0 ⊤).space :=
    inferInstanceAs (Subsingleton (⊤ : Opens (EuclideanSpace ℝ (Fin 0))))
  have h := B.isProperMap_core.isCompact_preimage (isCompact_univ_iff.2 inferInstance)
  rw [preimage_univ] at h
  exact isCompact_iff_compactSpace.2 (isCompact_univ_iff.1 h)

/-- The boundary of the core of a bordism consists of the images of the cores of its collars. -/
theorem frontier_core {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) :
    frontier B.core = B.source.image (range Y₀.incl) ∪ B.target.image (range Y₁.incl) :=
  B.frontier_core

/-- A connected surface that is not compact, as the plane or the cylinder, contains no core of a
bordism from the empty collar to itself, except the empty one. -/
theorem core_eq_empty (B : Bordism (emptyCollar (superDomain 0 0 ⊤)) (emptyCollar _))
    [PreconnectedSpace B.surface.total.space] [NoncompactSpace B.surface.total.space] :
    B.core = ∅ := by
  have h : IsClopen B.core := isClopen_iff_frontier_eq_empty.2 (by
    rw [B.frontier_core, range_eq_empty]
    simp [LocalHom.image])
  exact (isClopen_iff.1 h).resolve_right fun h => noncompact_univ _ (h ▸ isCompact_core B)

/-- The translation by `τ` at the one end and the identity at the other make the cylinder
`ℤ\𝔼^{2|1}` a bordism from the circle to itself if and only if `τ` lies in the closed upper half
plane. -/
theorem exists_cylinder_iff (hτ : ContDiffOn ℝ ∞ τ V) :
    (∃ B : Bordism (circle V q) (circle V q), (⟨B.surface, B.source, B.target⟩ :
      Σ F : EuclideanFamily (superDomain p q V),
        LocalHom (circle V q).total F.total × LocalHom (circle V q).total F.total) =
          ⟨cylinderFamily V q, .ofHom (translate q hτ), .ofHom (.id _)⟩) ↔
            ∀ s ∈ V, 0 ≤ (τ s).im := by
  refine ⟨fun ⟨B, hB⟩ s hs => ?_, fun h => ⟨cylinder q hτ fun s => h s s.2, rfl⟩⟩
  obtain ⟨F, i, j, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := B
  cases hB
  by_contra hn
  refine disjoint_left.1 h₇ ((mem_image_translate q hτ fun h => 0 < h).2 ?_)
    ((mem_image_id q).2 ((mem_minus_union_core q).2 (cylinderHeight_cover (⟨s, hs⟩, 0)).le))
  rw [cylinderHeight_cover, param_cover, Complex.zero_im, zero_sub]
  exact neg_pos.2 (not_le.1 hn)

/-- A map of bordisms that is the identity on the surface fixes the outgoing core. -/
theorem onTarget_apply {Y₀ Y₁ : Collar S} {B : Bordism Y₀ Y₁} (φ : Bordism.Map (.id S) B B)
    (h : φ.onSurface = .id _) (y) : φ.onTarget.germ.toFun y = y := by
  refine B.injective_outgoing ?_
  rw [← Germ.toFun_comp, φ.outgoing_comp, h, Germ.id_comp]

/-- A cylinder is isomorphic to the identity of the circle if and only if its height is zero. -/
theorem exists_map_refl_iff (hτ : ContDiffOn ℝ ∞ τ V) (h0 : ∀ s : V, 0 ≤ (τ s).im) :
    (∃ φ : Bordism.Map (.id _) (cylinder q hτ h0) (.refl (circle V q)), φ.IsFibrewise) ↔
      ∀ s ∈ V, (τ s).im = 0 := by
  refine ⟨fun ⟨φ, _⟩ s hs => ?_, fun h => ⟨cylinderMapRefl q hτ h,
    isFibrewise_cylinderMapRefl q hτ h⟩⟩
  obtain ⟨κ, -, hκ⟩ := φ.isIsometric
  by_contra h
  have h := half_pos ((h0 ⟨s, hs⟩).lt_of_ne' h)
  let w : ℂ := ((τ s).im / 2 : ℝ) * Complex.I
  have hw : ∀ᶠ z in 𝓝 w, 0 < z.im ∧ z.im < (τ s).im := by
    refine Complex.continuous_im.continuousAt.eventually ((Ioo_mem_nhds ?_ ?_))
    · simpa [w] using h
    · simpa [w] using h
  have hc {z : ℂ} (hz : 0 < z.im ∧ z.im < (τ s).im) :
      cover (⟨s, hs⟩, z) ∈ (cylinder q hτ h0).core := by
    refine (mem_core_cylinder q hτ h0).2 ?_
    rw [cylinderHeight_cover, param_cover]
    exact ⟨hz.1.le, hz.2.le⟩
  obtain ⟨a, u, hu, hau⟩ := exists_affine hκ (κ.2.1 (hc hw.self_of_nhds))
  obtain ⟨z, ⟨⟨hz, e⟩, hz'⟩, hne⟩ :=
    exists_im_ne_zero (a := a) (norm_ne_zero_iff.1 (hu ▸ one_ne_zero)) (hau.and hw)
  have h' := (range_incl_circle V q).subset
    ((Bordism.core_refl _).subset (κ.2.2 ⟨⟨_, hz⟩, hc hz', rfl⟩))
  exact hne ((cylinderHeight_cover (⟨s, hs⟩, a + u * z)).symm.trans
    ((congrArg cylinderHeight e).symm.trans h'))

/-- Cylinders are isomorphic, with the identity on both circles, if and only if they have the same
parameter up to integers. -/
theorem exists_map_cylinder_iff (hτ : ContDiffOn ℝ ∞ τ V) (hσ : ContDiffOn ℝ ∞ σ V)
    (h0 : ∀ s : V, 0 ≤ (τ s).im) (hσ0 : ∀ s : V, 0 ≤ (σ s).im) :
    (∃ φ : Bordism.Map (.id _) (cylinder q hτ h0) (cylinder q hσ hσ0),
      φ.onSource = .id _ ∧ φ.onTarget = .id _) ↔ ∀ s ∈ V, ∃ n : ℤ, σ s = τ s + n :=
  ⟨fun ⟨φ, h, h'⟩ s hs => exists_int_of_map φ h h' ⟨s, hs⟩, fun h => ⟨cylinderMap h, rfl, rfl⟩⟩

/-- Example: an isometry of neighbourhoods of the cores of two collars, that is an invertible map
`φ` of collars, gives a bordism between them, with `φ` as the incoming and the identity as the
outgoing map.  For the identity of a collar this is its identity bordism. -/
theorem exists_graph {Y' Y : Collar S} (φ : Collar.Map (.id S) Y' Y) (h : φ.IsFibrewise) :
    ∃ (B : Bordism Y' Y) (ψ : Bordism.Map (.id S) B (.refl Y)),
      ψ.IsFibrewise ∧ ψ.onSource = φ ∧ ψ.onTarget = .id Y := by
  obtain ⟨κ, V, ⟨hκ', e⟩, hκ, hi, hr, hc, hp, -⟩ := (isFibrewise_iff_exists_onto φ).1 h
  have hV : (Bordism.refl Y).core ⊆ (V : Set Y.total.space) := by
    rw [Bordism.core_refl, ← hc, ← hr]
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  let B₀ : Bordism Y Y := (Bordism.refl Y).sub (X := V) hV
  let σ : LocalHom Y'.total B₀.surface.total :=
    (LocalHom.toSub V).comp ((Bordism.refl Y).source.comp κ)
  have hσ (A : Set Y'.total.space) : σ.image A = Y.total.incl V ⁻¹' κ.image A :=
    (LocalHom.image_toSub_comp V _ A).trans (congrArg (Y.total.incl V ⁻¹' ·)
      ((LocalHom.image_comp _ κ A).trans (LocalHom.image_ofHom_id _)))
  have hB₀ (A : Set Y.total.space) : B₀.source.image A = Y.total.incl V ⁻¹' A :=
    (LocalHom.image_toSub_comp V _ A).trans (congrArg (Y.total.incl V ⁻¹' ·)
      (LocalHom.image_ofHom_id _))
  have hs : σ.image Y'.plus = B₀.source.image Y.plus := by
    rw [hσ, hB₀, hp]
    exact Set.ext fun x => and_iff_right x.2
  have hrem : Bordism.remainder σ B₀.target = Bordism.remainder B₀.source B₀.target := by
    rw [Bordism.remainder, hs]
    rfl
  let B : Bordism Y' Y :=
    { surface := B₀.surface
      source := σ
      target := B₀.target
      isIsometry_source := (Y.toEuclideanFamily.isIsometry_toSub V).comp
        ((Bordism.refl Y).isIsometry_source.comp hκ)
      isIsometry_target := B₀.isIsometry_target
      core_subset_source := fun y hy => LocalHom.mem_domain_comp.2
        ⟨LocalHom.mem_domain_comp.2 ⟨hκ'.1 hy, trivial⟩, hr.subset ⟨_, rfl⟩⟩
      core_subset_target := B₀.core_subset_target
      injOn_source := LocalHom.injOn_comp
        (LocalHom.injOn_comp hi.injOn Subtype.val_injective.injOn) Function.injective_id.injOn
      injOn_target := B₀.injOn_target
      disjoint_source := hs ▸ B₀.disjoint_source
      disjoint_target := B₀.disjoint_target
      isProperMap_core := by
        rw [hrem]
        exact B₀.isProperMap_core
      isThickening := fun V₀ V₁ h₀ h₁ => by
        have hW : IsOpen (κ.image V₀) := hκ.isOpenMap _ (V₀.2.preimage continuous_subtype_val)
        have hV₀ : σ.image (V₀ ∩ Y'.plus) = B₀.source.image (κ.image V₀ ∩ Y.plus) := by
          rw [hσ, hB₀]
          refine congrArg (Y.total.incl V ⁻¹' ·) (Subset.antisymm ?_ ?_)
          · rintro _ ⟨x, hx, rfl⟩
            exact ⟨⟨x, hx.1, rfl⟩, (hp.subset ⟨x, hx.2, rfl⟩).2⟩
          · rintro _ ⟨⟨x, hx, rfl⟩, hy⟩
            obtain ⟨z, hz, hzx⟩ := hp.superset ⟨hr.subset ⟨x, rfl⟩, hy⟩
            exact ⟨x, ⟨hx, hi hzx ▸ hz⟩, rfl⟩
        rw [hrem, hV₀]
        exact B₀.isThickening ⟨κ.image V₀, hW⟩ V₁ (hc ▸ κ.image_mono h₀) h₁ }
  have h₁ : (LocalHom.toSub V).image (Bordism.refl Y).core ⊆ B.core :=
    ((Bordism.refl Y).image_toSub_core hV).trans hrem.superset
  have h₂ : (LocalHom.ofHom (Y.total.incl V)).image B.core ⊆ (Bordism.refl Y).core :=
    (LocalHom.image_mono _ hrem.subset).trans ((Bordism.refl Y).image_incl_core hV)
  let ψ : Bordism.Map (.id S) B (.refl Y) :=
    { onSurface := Quot.mk _ ⟨.ofHom (Y.total.incl V), fun _ _ => trivial, h₂⟩
      isIsometric := ⟨_, rfl, (Y.toEuclideanFamily.subIncl V).isIsometry⟩
      onSource := φ
      onTarget := .id Y
      incoming_comp := (congrArg (Bordism.refl Y).incoming.comp e).trans
        (Germ.incl_comp_toSub_comp hV h₁ h₂ _).symm
      outgoing_comp := (Germ.comp_id _).trans (Germ.incl_comp_toSub_comp hV h₁ h₂ _).symm }
  refine ⟨B, ψ, ψ.isFibrewise_iff.2 ⟨(Germ.isFibrewise_iff φ.proj_toFun).1 h,
    Function.bijective_id, fun x y hxy => ?_, fun y => ?_⟩, rfl, rfl⟩
  · exact Subtype.ext (Subtype.ext (congrArg (fun z : (Bordism.refl Y).core => z.1) hxy))
  · exact ⟨⟨⟨y.1, hV y.2⟩, h₁ ⟨⟨y.1, hV y.2⟩, y.2, rfl⟩⟩, rfl⟩

/-- The bordism of an isometry is unique up to an isomorphism that is the identity on both
collars. -/
theorem exists_map_of_graph {Y' Y : Collar S} {B B' : Bordism Y' Y}
    {ψ : Bordism.Map (.id S) B (.refl Y)} {ψ' : Bordism.Map (.id S) B' (.refl Y)}
    (h : ψ.IsFibrewise) (h' : ψ'.IsFibrewise) (e : ψ.onSource = ψ'.onSource)
    (e' : ψ.onTarget = ψ'.onTarget) :
    ∃ χ : Bordism.Map (.id S) B B', χ.IsFibrewise ∧ χ.onSource = .id Y' ∧ χ.onTarget = .id Y := by
  obtain ⟨κ, hκ, -, k⟩ := ψ'.exists_inverse h'
  exact ⟨κ.comp ψ, ⟨hκ.1.comp h.1, hκ.2.1.comp h.2.1, hκ.2.2.comp h.2.2⟩,
    (congrArg κ.onSource.comp e).trans (congrArg Bordism.Map.onSource k),
    (congrArg κ.onTarget.comp e').trans (congrArg Bordism.Map.onTarget k)⟩

/-- A bordism is isomorphic to every neighbourhood of its core. -/
theorem exists_sub_bordism {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁)
    {X : Opens B.surface.total.space} (h : B.core ⊆ X) :
    ∃ (B' : Bordism Y₀ Y₁) (φ : Bordism.Map (.id S) B' B) (ψ : Bordism.Map (.id S) B B'),
      B'.surface = B.surface.sub X ∧ φ.onSurface.comp ψ.onSurface = .id _ ∧
        ψ.onSurface.comp φ.onSurface = .id _ :=
  ⟨B.sub h, B.subIncl h, B.toSub h, rfl, B.subIncl_comp_toSub h, B.toSub_comp_subIncl h⟩

/-- Any two bordisms with a common collar can be glued. -/
theorem exists_gluing {Y₀ Y₁ Y₂ : Collar S} (B₁ : Bordism Y₀ Y₁) (B₂ : Bordism Y₁ Y₂) :
    ∃ (B : Bordism Y₀ Y₂) (g₁ : Germ B₁.core B.core) (g₂ : Germ B₂.core B.core),
      Bordism.IsGluing g₁ g₂ :=
  B₁.exists_gluing B₂

/-- The identity of the incoming collar is a unit of gluing. -/
theorem exists_isGluing_reflLeft {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) :
    ∃ g : Germ (Bordism.refl Y₀).core B.core, Bordism.IsGluing (B := B) g (.id B.core) :=
  ⟨_, B.isGluing_reflLeft⟩

/-- So is the identity of the outgoing collar. -/
theorem exists_isGluing_reflRight {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) :
    ∃ g : Germ (Bordism.refl Y₁).core B.core, Bordism.IsGluing (B := B) (.id B.core) g :=
  ⟨_, B.isGluing_reflRight⟩

/-- A map of identity bordisms is the same map on both collars. -/
theorem onSource_eq_onTarget {f : CSManifold.Hom S' S} {Y' : Collar S'} {Y : Collar S}
    (φ : Bordism.Map f (.refl Y') (.refl Y)) : φ.onSource = φ.onTarget := by
  have key (g : Germ (range Y'.incl) (range Y.incl)) :
      (Germ.ofSubset (Bordism.core_refl Y).subset).comp ((Bordism.refl Y).incoming.comp g) = g :=
    (Germ.comp_assoc _ _ _).symm.trans ((congrArg (Germ.comp · g)
      (Germ.ofSubset_comp_ofSubset (Bordism.core_refl Y).superset _)).trans (Germ.id_comp g))
  exact Collar.Map.ext ((key _).symm.trans ((congrArg _
    (φ.incoming_comp.trans φ.outgoing_comp.symm)).trans (key _)))

/-- A bordism that is glued from two identities has equal incoming and outgoing maps. -/
theorem incoming_eq_outgoing {Y : Collar S} {B : Bordism Y Y}
    {g₁ g₂ : Germ (Bordism.refl Y).core B.core}
    (h : Bordism.IsGluing (B₁ := .refl Y) (B₂ := .refl Y) g₁ g₂) : B.incoming = B.outgoing :=
  h.2.1.1.symm.trans (h.2.1.2.2.trans h.2.1.2.1)

/-- The cores of two bordisms meet, after gluing, only in the core of the collar in the middle. -/
theorem apply_eq_iff {Y₀ Y₁ Y₂ : Collar S} {B₁ : Bordism Y₀ Y₁} {B₂ : Bordism Y₁ Y₂}
    {B : Bordism Y₀ Y₂} {g₁ : Germ B₁.core B.core} {g₂ : Germ B₂.core B.core}
    (h : Bordism.IsGluing g₁ g₂) {x y} : g₁.toFun x = g₂.toFun y ↔
      ∃ z, B₁.outgoing.toFun z = x ∧ B₂.incoming.toFun z = y := by
  obtain ⟨-, ⟨-, -, h⟩, hb, -⟩ := h
  have h (z) : g₁.toFun (B₁.outgoing.toFun z) = g₂.toFun (B₂.incoming.toFun z) := by
    rw [← Germ.toFun_comp, ← Germ.toFun_comp, h]
  refine ⟨fun e => ?_, by rintro ⟨z, rfl, rfl⟩; exact h z⟩
  by_cases hx : x ∈ range B₁.outgoing.toFun
  · obtain ⟨z, rfl⟩ := hx
    exact ⟨z, rfl, Sum.inr_injective (hb (a₁ := .inr _) (a₂ := .inr y) ((h z).symm.trans e))⟩
  · exact (Sum.inl_ne_inr (hb (a₁ := .inl ⟨x, hx⟩) (a₂ := .inr y) e)).elim

/-- Cylinders are glued by adding their parameters, up to integers. -/
theorem exists_isGluing_iff (hτ : ContDiffOn ℝ ∞ τ V) (hτ' : ContDiffOn ℝ ∞ τ' V)
    (hσ : ContDiffOn ℝ ∞ σ V) (h0 : ∀ s : V, 0 ≤ (τ s).im) (h0' : ∀ s : V, 0 ≤ (τ' s).im)
    (hσ0 : ∀ s : V, 0 ≤ (σ s).im) :
    (∃ g₁ g₂, Bordism.IsGluing (B₁ := cylinder q hτ h0) (B₂ := cylinder q hτ' h0')
      (B := cylinder q hσ hσ0) g₁ g₂) ↔ ∀ s ∈ V, ∃ n : ℤ, σ s = τ' s + τ s + n :=
  ⟨fun ⟨_, _, g⟩ s hs => exists_int_of_isGluing g ⟨s, hs⟩, fun h =>
    ⟨_, _, isGluing_cylinder q hτ hτ' hσ (fun s hs => wind_eq_iff.2 (h s hs)) h0 h0' hσ0⟩⟩

/-- The tori with the periods `1` and `τ` are glued from two annuli. -/
theorem exists_isGluing_torus (hτ : ContDiffOn ℝ ∞ τ V) (h0 : ∀ s : V, 0 < (τ s).im)
    (ε : ℤˣ × ℤˣ) : ∃ g₁ g₂, Bordism.IsGluing (B₁ := SuperTorus.firstAnnulus (q := q) hτ h0 ε)
      (B₂ := SuperTorus.secondAnnulus hτ h0 ε) (B := SuperTorus.torus hτ h0 ε) g₁ g₂ :=
  SuperTorus.exists_isGluing_torus hτ h0 ε

/-- Over one parameter space the fibrewise invertible maps of bordisms are the isomorphisms. -/
theorem isFibrewise_iff {Y₀ Y₁ Z₀ Z₁ : Collar S} {B : Bordism Y₀ Y₁} {B' : Bordism Z₀ Z₁}
    (φ : Bordism.Map (.id S) B B') : φ.IsFibrewise ↔
      ∃ ψ : Bordism.Map (.id S) B' B, φ.comp ψ = .id B' ∧ ψ.comp φ = .id B :=
  ⟨fun h => (φ.exists_inverse h).imp fun _ h => h.2, fun ⟨_, h, h'⟩ => φ.isFibrewise_iff.2
    ⟨Germ.bijective_of_comp_eq_id (congrArg (fun χ => χ.onSource.germ) h)
        (congrArg (fun χ => χ.onSource.germ) h'),
      Germ.bijective_of_comp_eq_id (congrArg (fun χ => χ.onTarget.germ) h)
        (congrArg (fun χ => χ.onTarget.germ) h'),
      Germ.bijective_of_comp_eq_id (congrArg Bordism.Map.onSurface h)
        (congrArg Bordism.Map.onSurface h')⟩⟩

/-- The map from an empty bordism to one that is not empty is not fibrewise invertible, so it is no
isomorphism. -/
theorem not_isFibrewise {Y₀ Y₁ Z₀ Z₁ : Collar S} {B : Bordism Y₀ Y₁} {B' : Bordism Z₀ Z₁}
    [IsEmpty B.core] [Nonempty B'.core] (φ : Bordism.Map (.id S) B B') : ¬φ.IsFibrewise :=
  fun h => isEmptyElim ((φ.exists_inverse h).choose.onSurface.toFun (Classical.arbitrary B'.core))

/-- A bordism is the disjoint union of itself and itself only if its core is empty. -/
theorem isUnion_id_id_iff {Y₀ Y₁ : Collar S} (B : Bordism Y₀ Y₁) :
    (Bordism.Map.id B).IsUnion (.id B) ↔ B.core = ∅ := by
  refine ⟨fun h => eq_empty_of_forall_notMem fun x hx => ?_, fun h => ?_⟩
  · exact Sum.inl_ne_inr (h.2.2.1 (a₁ := .inl ⟨x, hx⟩) (a₂ := .inr ⟨x, hx⟩) rfl)
  · have : IsEmpty B.core := isEmpty_coe_sort.2 h
    exact Bordism.isUnion_id _

end Bordism

end FurtherTheory.BordismTests
