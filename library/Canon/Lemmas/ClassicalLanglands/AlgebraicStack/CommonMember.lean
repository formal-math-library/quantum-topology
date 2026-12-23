import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.CommonRestriction
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenComponents
import Canon.Lemmas.FurtherProofs.BasicBundle.SmoothChart

/-!
# Common members of two smooth charts

Two smooth charts of a stack that meet a family over an irreducible base meet each other, and if
their bases are irreducible, they have a common rational point inside given open subsets.

## Main results

* `ClassicalLanglands.isSchematicAt_of_isOpenImmersion`: open parts of charts.
* `ClassicalLanglands.exists_common_member`, `ClassicalLanglands.exists_common_point`.
* `ClassicalLanglands.exists_common_member_of_isLinked`: charts that meet linked members.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry
open CategoryTheory.Functor CategoryTheory.Functor.IsFiberedInGroupoids

namespace ClassicalLanglands

section General

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B} {x y t : 𝒳}

/-- The image of a smooth chart in the base of a family is open and contains each common member. -/
theorem exists_product_range_isOpen (hx : p.IsSchematicAt @Smooth x) (t : 𝒳) :
    ∃ (c : 𝒳) (_ : c ⟶ x) (ψ : c ⟶ t), IsOpen (Set.range (p.map ψ).left) ∧
      ∀ a : 𝒳, (a ⟶ x) → ∀ m : a ⟶ t,
        Set.range (p.map m).left ⊆ Set.range (p.map ψ).left := by
  obtain ⟨c, φ, ψ, ⟨hc⟩, hψ⟩ := hx t
  have : Smooth (p.map ψ).left := hψ
  refine ⟨c, φ, ψ, (p.map ψ).left.isOpenMap.isOpen_range, fun a l m ↦ ?_⟩
  obtain ⟨n, -, hn⟩ := BinaryFan.IsLimit.lift' hc l m
  rintro _ ⟨s, rfl⟩
  exact ⟨(p.map n).left s, by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← p.map_comp, show n ≫ ψ = m from hn]⟩

variable [p.IsFiberedInGroupoids]

/-- **The restriction of a chart to an open part of its base** has the same properties that are
local at the source, for example smoothness. -/
theorem isSchematicAt_of_isOpenImmersion {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] (hx : p.IsSchematicAt P x) (m : y ⟶ x)
    [IsOpenImmersion (p.map m).left] : p.IsSchematicAt P y := fun t ↦ by
  obtain ⟨c, φ, ψ, ⟨hc⟩, hψ⟩ := hx t
  let V : (p.obj c).left.Opens := (p.map φ).left ⁻¹ᵁ (p.map m).left.opensRange
  let j : Over.mk (V.ι ≫ (p.obj c).hom) ⟶ p.obj c := Over.homMk V.ι
  let i := restrictMap p c j
  have hi : (p.map i).left = (eqToHom (restrict_obj p c j)).left ≫ V.ι := by
    rw [map_restrictMap]
    rfl
  have : IsIso (eqToHom (restrict_obj p c j)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (eqToHom _)))
  have : IsOpenImmersion (p.map i).left := hi ▸ inferInstance
  have hr : Set.range (p.map i).left = V := by
    rw [hi, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      Set.range_eq_univ.2 (eqToHom (restrict_obj p c j)).left.surjective, Set.image_univ,
      Scheme.Opens.range_ι]
  have hmap {a b d : 𝒳} (f : a ⟶ b) (g : b ⟶ d) (s : (p.obj a).left) :
      (p.map (f ≫ g)).left s = (p.map g).left ((p.map f).left s) := by
    rw [p.map_comp, Over.comp_left, Scheme.Hom.comp_apply]
  have hm : Set.range (p.map (i ≫ φ)).left ⊆ Set.range (p.map m).left := by
    rintro _ ⟨s, rfl⟩
    rw [hmap]
    exact hr.le ⟨s, rfl⟩
  obtain ⟨φ', hφ'⟩ := exists_lift_of_range_subset m (i ≫ φ) hm
  have key (a : 𝒳) (f : a ⟶ y) (g : a ⟶ t) : ∃! l : a ⟶ restrict p c j, l ≫ φ' = f ∧
      l ≫ i ≫ ψ = g := by
    obtain ⟨l, hl, hl'⟩ := BinaryFan.IsLimit.lift' hc (f ≫ m) g
    replace hl : l ≫ φ = f ≫ m := hl
    replace hl' : l ≫ ψ = g := hl'
    have hi' : Set.range (p.map l).left ⊆ Set.range (p.map i).left := by
      rintro _ ⟨s, rfl⟩
      exact hr.ge ⟨(p.map f).left s, by rw [← hmap, ← hmap, hl]⟩
    obtain ⟨l', e⟩ := exists_lift_of_range_subset i l hi'
    refine ⟨l', ⟨hom_ext_of_mono (p := p) m ?_, by rw [← Category.assoc, e, hl']⟩, fun q hq ↦
      hom_ext_of_mono (p := p) i (BinaryFan.IsLimit.hom_ext hc ?_ ?_)⟩
    · rw [Category.assoc, hφ', ← Category.assoc, e, hl]
    · show (q ≫ i) ≫ φ = (l' ≫ i) ≫ φ
      rw [e, hl, ← hq.1, Category.assoc, Category.assoc, hφ']
    · show (q ≫ i) ≫ ψ = (l' ≫ i) ≫ ψ
      rw [e, hl', ← hq.2, Category.assoc]
  refine ⟨_, φ', i ≫ ψ, ⟨BinaryFan.IsLimit.mk _ (fun f g ↦ (key _ f g).choose)
    (fun f g ↦ (key _ f g).choose_spec.1.1) (fun f g ↦ (key _ f g).choose_spec.1.2)
    fun f g l h h' ↦ (key _ f g).choose_spec.2 l ⟨h, h'⟩⟩, ?_⟩
  rw [p.map_comp, Over.comp_left]
  exact IsZariskiLocalAtSource.comp hψ _

/-- **Two smooth charts that meet a family over an irreducible base meet each other.** -/
theorem exists_common_member (hx : p.IsSchematicAt @Smooth x) (hy : p.IsSchematicAt @Smooth y)
    [PreirreducibleSpace (p.obj t).left] {a b : 𝒳} [ha : Nonempty (p.obj a).left]
    [hb : Nonempty (p.obj b).left] (i : a ⟶ x) (m : a ⟶ t) (j : b ⟶ y) (n : b ⟶ t) :
    ∃ e : 𝒳, Nonempty (p.obj e).left ∧ Nonempty (e ⟶ x) ∧ Nonempty (e ⟶ y) := by
  obtain ⟨c, φ, ψ, hψ, h⟩ := exists_product_range_isOpen hx t
  obtain ⟨d, φ', ψ', hψ', h'⟩ := exists_product_range_isOpen hy t
  obtain ⟨e, he, ⟨l⟩, ⟨l'⟩⟩ := exists_common_restriction ψ ψ' (nonempty_preirreducible_inter hψ hψ'
    ((Set.range_nonempty _).mono (h a i m)) ((Set.range_nonempty _).mono (h' b j n)))
  exact ⟨e, he, ⟨l ≫ φ⟩, ⟨l' ≫ φ'⟩⟩

/-- Members of families over irreducible bases that are linked through further members. -/
abbrev IsLinked (p : 𝒳 ⥤ Over B) : 𝒳 → 𝒳 → Prop :=
  Relation.ReflTransGen fun a b ↦ Nonempty (p.obj b).left ∧
    ∃ t : 𝒳, PreirreducibleSpace (p.obj t).left ∧ Nonempty (a ⟶ t) ∧ Nonempty (b ⟶ t)

/-- **Two smooth charts that meet linked members meet each other**, if smooth charts over
irreducible bases meet all objects and the charts are over irreducible bases. -/
theorem exists_common_member_of_isLinked
    (h : ∀ b : 𝒳, Nonempty (p.obj b).left → ∃ z e : 𝒳, p.IsSchematicAt @Smooth z ∧
      PreirreducibleSpace (p.obj z).left ∧ Nonempty (p.obj e).left ∧ Nonempty (e ⟶ z) ∧
        Nonempty (e ⟶ b))
    (hx : p.IsSchematicAt @Smooth x) (hy : p.IsSchematicAt @Smooth y)
    [PreirreducibleSpace (p.obj x).left] {a b : 𝒳} [Nonempty (p.obj a).left]
    (hab : IsLinked p a b) (i : a ⟶ x) (j : b ⟶ y) :
    ∃ e : 𝒳, Nonempty (p.obj e).left ∧ Nonempty (e ⟶ x) ∧ Nonempty (e ⟶ y) := by
  obtain ⟨z, hz, _, ⟨d, _, ⟨l⟩, ⟨m⟩⟩, c, _, ⟨n⟩, ⟨q⟩⟩ : ∃ z : 𝒳, p.IsSchematicAt @Smooth z ∧
      PreirreducibleSpace (p.obj z).left ∧
      (∃ e, Nonempty (p.obj e).left ∧ Nonempty (e ⟶ z) ∧ Nonempty (e ⟶ b)) ∧
        ∃ e, Nonempty (p.obj e).left ∧ Nonempty (e ⟶ z) ∧ Nonempty (e ⟶ x) := by
    clear j
    induction hab with
    | refl => exact ⟨x, hx, ‹_›, ⟨a, ‹_›, ⟨i⟩, ⟨𝟙 a⟩⟩, a, ‹_›, ⟨i⟩, ⟨i⟩⟩
    | tail _ hb ih =>
      obtain ⟨z, hz, _, ⟨d, _, ⟨l⟩, ⟨m⟩⟩, c, _, ⟨n⟩, ⟨q⟩⟩ := ih
      obtain ⟨hb, t, _, ⟨u⟩, ⟨v⟩⟩ := hb
      obtain ⟨z', e', hz', h', _, ⟨l'⟩, ⟨m'⟩⟩ := h _ hb
      obtain ⟨r, _, ⟨r₁⟩, ⟨r₂⟩⟩ := exists_common_member hz hz' l (m ≫ u) l' (m' ≫ v)
      exact ⟨z', hz', h', ⟨e', ‹_›, ⟨l'⟩, ⟨m'⟩⟩, exists_common_member hz' hx r₂ r₁ q n⟩
  exact exists_common_member hx hy q n (m ≫ j) l

end General

variable {k : Type u} [Field k] {𝒳 : Type w} [Category.{u} 𝒳]
  {p : 𝒳 ⥤ Over (Spec (CommRingCat.of k))} [p.IsFiberedInGroupoids] {x y : 𝒳}

/-- The smooth charts of a smooth stack over irreducible bases meet all objects. -/
theorem exists_irreducible_chart {d : ℤ} (hp : p.IsSmoothOfDimension d) (b : 𝒳)
    [Nonempty (p.obj b).left] : ∃ z e : 𝒳, p.IsSchematicAt @Smooth z ∧
      PreirreducibleSpace (p.obj z).left ∧ Nonempty (p.obj e).left ∧ Nonempty (e ⟶ z) ∧
        Nonempty (e ⟶ b) := by
  obtain ⟨a, ha, h⟩ := hp
  obtain ⟨c, φ, ψ, -, -, hs⟩ := ha b
  obtain ⟨w, -⟩ := hs.surj (Classical.arbitrary (p.obj b).left)
  obtain ⟨a', j, r, n, _, ⟨u, hu⟩, hr, hn, -⟩ := h ((p.map φ).left w)
  have : Smooth (p.obj a').hom := SmoothOfRelativeDimension.smooth n _
  have hr' : p.IsSchematicAt @Smooth a' := fun t ↦ by
    obtain ⟨c, φ, ψ, hc, hψ⟩ := hr t
    exact ⟨c, φ, ψ, hc, SmoothOfRelativeDimension.smooth r _⟩
  let V : (p.obj a').left.Opens := ⟨irreducibleComponent u,
    Scheme.isOpen_of_mem_irreducibleComponents_of_smooth (p.obj a').hom
      (irreducibleComponent_mem_irreducibleComponents u)⟩
  let i : Over.mk (V.ι ≫ (p.obj a').hom) ⟶ p.obj a' := Over.homMk V.ι
  have hi : (p.map (restrictMap p a' i)).left = (eqToHom (restrict_obj p a' i)).left ≫ V.ι := by
    rw [map_restrictMap]
    rfl
  have : IsIso (eqToHom (restrict_obj p a' i)).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (eqToHom _)))
  have : IsOpenImmersion (p.map (restrictMap p a' i)).left := hi ▸ inferInstance
  have hV : PreirreducibleSpace V :=
    Subtype.preirreducibleSpace isIrreducible_irreducibleComponent.isPreirreducible
  obtain ⟨s, hs⟩ := (eqToHom (restrict_obj p a' i)).left.surjective ⟨u, mem_irreducibleComponent⟩
  obtain ⟨e, he, ⟨l⟩, ⟨m⟩⟩ := exists_common_restriction φ (restrictMap p a' i ≫ j)
    ⟨(p.map φ).left w, ⟨w, rfl⟩, s, by
      rw [p.map_comp, Over.comp_left, Scheme.Hom.comp_apply, hi, Scheme.Hom.comp_apply, hs]
      exact hu⟩
  have : IsZariskiLocalAtSource @Smooth :=
    HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Smooth)
  exact ⟨_, e, isSchematicAt_of_isOpenImmersion hr' (restrictMap p a' i),
    (restrict_obj p a' i).symm ▸ hV, he, ⟨m⟩, ⟨l ≫ ψ⟩⟩

variable [IsAlgClosed k]

/-- **Smooth charts with a common member have a common rational point** inside given open subsets
of their irreducible bases. -/
theorem exists_common_point (hx : p.IsSchematicAt @Smooth x) (hy : p.IsSchematicAt @Smooth y)
    [PreirreducibleSpace (p.obj x).left] [PreirreducibleSpace (p.obj y).left]
    [LocallyOfFiniteType (p.obj x).hom] [LocallyOfFiniteType (p.obj y).hom] {e : 𝒳}
    [Nonempty (p.obj e).left] (i : e ⟶ x) (j : e ⟶ y) {U : (p.obj x).left.Opens}
    {V : (p.obj y).left.Opens} (hU : (U : Set (p.obj x).left).Nonempty)
    (hV : (V : Set (p.obj y).left).Nonempty) :
    ∃ (b : 𝒳) (_ : p.obj b = pointBase k) (m : b ⟶ x) (n : b ⟶ y),
      (∀ s, (p.map m).left s ∈ U) ∧ ∀ s, (p.map n).left s ∈ V := by
  obtain ⟨c, φ, ψ, ⟨hc⟩, hψ⟩ := hx y
  obtain ⟨d, χ, ω, ⟨hd⟩, hω⟩ := hy x
  have : Smooth (p.map ψ).left := hψ
  have : Smooth (p.map ω).left := hω
  obtain ⟨l, hl, -⟩ := BinaryFan.IsLimit.lift' hc i j
  -- the product of the charts is smooth over both
  let q : c ≅ d := hc.conePointUniqueUpToIso (BinaryFan.isLimitFlip hd)
  have hq : q.hom ≫ ω = φ :=
    hc.conePointUniqueUpToIso_hom_comp (BinaryFan.isLimitFlip hd) ⟨WalkingPair.left⟩
  have : Smooth (p.map φ).left := by
    have : IsIso (p.map q.hom).left := inferInstanceAs (IsIso ((p ⋙ Over.forget _).map q.hom))
    rw [← hq, p.map_comp, Over.comp_left]
    infer_instance
  have he : Nonempty (p.obj c).left := ‹Nonempty (p.obj e).left›.map (p.map l).left
  obtain ⟨_, ⟨v, rfl⟩, hv⟩ := nonempty_preirreducible_inter
    (p.map ψ).left.isOpenMap.isOpen_range V.2 (Set.range_nonempty _) hV
  obtain ⟨_, ⟨w, hw, rfl⟩, hw'⟩ := nonempty_preirreducible_inter
    ((p.map φ).left.isOpenMap _ ((p.map ψ).left ⁻¹ᵁ V).2) U.2 (⟨_, v, hv, rfl⟩) hU
  have : LocallyOfFiniteType (p.obj c).hom := by
    rw [← Over.w (p.map ψ)]
    infer_instance
  obtain ⟨z, hz, hzW⟩ := exists_point_mem (p.obj c).hom
    (((p.map φ).left ⁻¹ᵁ U) ⊓ ((p.map ψ).left ⁻¹ᵁ V)).2.isLocallyClosed ⟨w, hw', hw⟩
  let z' : pointBase k ⟶ p.obj c := Over.homMk z hz
  refine ⟨restrict p c z', restrict_obj p c z', restrictMap p c z' ≫ φ, restrictMap p c z' ≫ ψ,
    fun s ↦ ?_, fun s ↦ ?_⟩
  all_goals
    rw [p.map_comp, map_restrictMap, Over.comp_left, Over.comp_left, Scheme.Hom.comp_apply,
      Scheme.Hom.comp_apply]
  · exact (hzW _).1
  · exact (hzW _).2

end ClassicalLanglands
