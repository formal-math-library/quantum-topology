import Canon.FactorizationHomology.IntervalAlgebra
import Canon.FactorizationHomology.SurfacePreimage
import Canon.Lemmas.Checks.FactorizationHomology.AbsoluteColimit
import Canon.Lemmas.Checks.FactorizationHomology.ComponentsExact
import Canon.Lemmas.FactorizationHomology.IntervalComponents

/-!
# Chains on a surface with a function to an interval

Let `f` be a function on a surface with values in `[-1, 1]`, and let `A` be an abelian group.  The
preimages of the disc-like subsets of `[-1, 1]` that contain both end points are open subsurfaces.
If the chains on the preimage of `[-1, b)` all come from that of `[-1, a)`, for `a ≤ b`, and in the
same way at the other end, the chains on the surface are the colimit of those on these preimages,
and every functor out of the category of sets keeps this colimit.

## Main definitions and results

* `Checks.CollarChains.preimages`, `Checks.CollarChains.preimagesCocone`: the diagram of the
  preimages, and its cocone of inclusions.
* `Checks.CollarChains.nonempty_isColimit`
-/

open Set CategoryTheory Limits FactorizationHomology FactorizationHomology.IntervalOp
open Checks.ComponentsExact

noncomputable section

namespace Checks.CollarChains

variable {s : Bool} (M : Surface.{0} s) (f : C(M, ℝ)) (hf : ∀ x, f x ∈ Icc (-1 : ℝ) 1)

/-- The disc-like open subsets of `[-1, 1]` that contain both end points. -/
abbrev Ends : Type 1 := Disc.containsEnds.{0}.FullSubcategory

/-- The preimages of the disc-like subsets with both end points. -/
def preimages : Ends ⥤ Surface.{0} s where
  obj U := M.restrict (M.preimageOpens f hf U.obj.down)
  map a := M.homOfLE fun _ hx => a.hom.down.down hx
  map_id _ := M.homOfLE_refl _
  map_comp _ _ := (M.homOfLE_comp _ _).symm

/-- The inclusions of the preimages in the surface. -/
def preimagesCocone : Cocone (preimages M f hf) where
  pt := M
  ι :=
    { app := fun _ => M.ofRestrict _
      naturality := fun _ _ _ => (M.homOfLE_ofRestrict _).trans (Category.comp_id _).symm }

/-- Disc-like subsets. -/
abbrev DiscSet : Type := {U : Set ℝ // IsDiscLike (Icc (-1 : ℝ) 1) U}

/-- The intervals at the lower end are basic. -/
theorem isBasic_Ico {a : ℝ} (ha : -1 < a) (ha' : a ≤ 1) : IsBasic (Icc (-1) 1) (Ico (-1) a) :=
  isBasic_Icc_iff.2 (.inl ⟨a, ha, ha', rfl⟩)

/-- The intervals at the upper end are basic. -/
theorem isBasic_Ioc {b : ℝ} (hb : -1 ≤ b) (hb' : b < 1) : IsBasic (Icc (-1) 1) (Ioc b 1) :=
  isBasic_Icc_iff.2 (.inr (.inr ⟨b, hb, hb', rfl⟩))

/-- An interval at the lower end, as a disc-like subset. -/
def lower (a : ℝ) (ha : -1 < a) (ha' : a ≤ 1) : DiscSet :=
  ⟨Ico (-1) a, (isBasic_Ico ha ha').isDiscLike⟩

/-- An interval at the upper end, as a disc-like subset. -/
def upper (b : ℝ) (hb : -1 ≤ b) (hb' : b < 1) : DiscSet :=
  ⟨Ioc b 1, (isBasic_Ioc hb hb').isDiscLike⟩

variable {M f hf}

/-- The inclusion of the preimages of two disc-like subsets. -/
def incl {U U' : DiscSet} (h : U.1 ⊆ U'.1) :
    M.restrict (M.preimageOpens f hf U) ⟶ M.restrict (M.preimageOpens f hf U') :=
  M.homOfLE fun _ hx => h hx

variable {A : Type}

/-- Chains are pushed along two inclusions at once. -/
theorem push_incl_incl [AddCommMonoid A] {U U' U'' : DiscSet} (h : U.1 ⊆ U'.1) (h' : U'.1 ⊆ U''.1)
    (x : Chains A (M.restrict (M.preimageOpens f hf U))) :
    push A (incl (hf := hf) h') (push A (incl h) x) = push A (incl (h.trans h')) x :=
  (push_comp _ _ x).symm.trans (congrArg (push A · x) (M.homOfLE_comp _ _))

/-- Chains are pushed to the surface along an inclusion. -/
theorem push_ofRestrict_incl [AddCommMonoid A] {U U' : DiscSet} (h : U.1 ⊆ U'.1)
    (x : Chains A (M.restrict (M.preimageOpens f hf U))) :
    push A (M.ofRestrict (M.preimageOpens f hf U')) (push A (incl h) x) =
      push A (M.ofRestrict (M.preimageOpens f hf U)) x :=
  (push_comp _ _ x).symm.trans (congrArg (push A · x) (M.homOfLE_ofRestrict _))

/-- Chains on the preimage of a union of two disc-like subsets are sums of chains on the
preimages of the parts. -/
theorem exists_add_incl [AddCommMonoid A] {U₁ U₂ U : DiscSet} (h₁ : U₁.1 ⊆ U.1) (h₂ : U₂.1 ⊆ U.1)
    (h : U.1 ⊆ U₁.1 ∪ U₂.1) (x : Chains A (M.restrict (M.preimageOpens f hf U))) :
    ∃ a b, push A (incl (hf := hf) h₁) a + push A (incl (hf := hf) h₂) b = x := by
  refine exists_add_eq (fun y => ?_) x
  obtain ⟨y, hy⟩ := y
  exact (h hy).imp (fun hy' => ⟨⟨y, hy'⟩, M.toContinuousMap_homOfLE _ _⟩)
    fun hy' => ⟨⟨y, hy'⟩, M.toContinuousMap_homOfLE _ _⟩

/-- A disc-like subset with both end points, as an object of their category. -/
def ends (U : DiscSet) (h₀ : -1 ∈ U.1) (h₁ : 1 ∈ U.1) : Ends := ⟨⟨U⟩, h₀, h₁⟩

/-- An inclusion, as a morphism. -/
def endsHom {U U' : Ends} (h : U.obj.down.1 ⊆ U'.obj.down.1) : U ⟶ U' :=
  ObjectProperty.homMk ⟨⟨h⟩⟩

/-- The complement of a closed interval inside `(-1, 1)`. -/
def gap (a b : ℝ) (ha : -1 < a) (hab : a ≤ b) (hb : b < 1) : DiscSet :=
  ⟨Ico (-1) a ∪ Ioc b 1, isDiscLike_Ico_union_Ioc ha hab hb⟩

/-- **The chains on the surface are an absolute colimit.**  If the chains on the preimages of the
intervals at either end all come from smaller intervals at that end, then the chains on the surface
are the colimit of the chains on the preimages of the disc-like subsets with both end points, and
every functor keeps the colimit. -/
theorem nonempty_isColimit [AddCommGroup A]
    (hlow : ∀ {a b : ℝ} (ha : -1 < a) (hab : a ≤ b) (hb : b ≤ 1), Function.Surjective
      (push A (incl (hf := hf) (U := lower a ha (hab.trans hb)) (U' := lower b (ha.trans_le hab) hb)
        (Ico_subset_Ico_right hab))))
    (hup : ∀ {a b : ℝ} (ha : -1 ≤ a) (hab : a ≤ b) (hb : b < 1), Function.Surjective
      (push A (incl (hf := hf) (U := upper b (ha.trans hab) hb) (U' := upper a ha (hab.trans_lt hb))
        (Ioc_subset_Ioc_left hab))))
    {C : Type*} [Category* C] (Φ : Type ⥤ C) :
    Nonempty (IsColimit (Φ.mapCocone ((Surface.planeComponents s ⋙ finsuppFunctor A).mapCocone
      (preimagesCocone M f hf)))) := by
  let L := lower (1 / 2) (by norm_num) (by norm_num)
  let R := upper (-1 / 2) (by norm_num) (by norm_num)
  let L' := lower (-1 / 2) (by norm_num) (by norm_num)
  let R' := upper (1 / 2) (by norm_num) (by norm_num)
  let K : DiscSet := ⟨Ioo (-1 / 2) (1 / 2), (isBasic_Icc_iff.2 (.inr (.inl
    ⟨-1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩))).isDiscLike⟩
  let o := gap (-1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let l := gap (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let r := gap (-1 / 2) (-1 / 2) (by norm_num) (by norm_num) (by norm_num)
  let m : DiscSet := ⟨Ico (-1) (-1 / 2) ∪ Ioo (-1 / 2) (1 / 2) ∪ Ioc (1 / 2) 1,
    isDiscLike_Ico_union_Ioo_union_Ioc (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)⟩
  have hcov (x : M) : x ∈ range (Surface.Hom.toContinuousMap (M.ofRestrict
      (M.preimageOpens f hf L))) ∨ x ∈ range (Surface.Hom.toContinuousMap (M.ofRestrict
        (M.preimageOpens f hf R))) := by
    rcases lt_or_ge (f x) (1 / 2) with h | h
    · exact .inl ⟨⟨x, (hf x).1, h⟩, M.toContinuousMap_ofRestrict _ _⟩
    · exact .inr ⟨⟨x, by linarith, (hf x).2⟩, M.toContinuousMap_ofRestrict _ _⟩
  have hLo : L'.1 ⊆ o.1 := subset_union_left
  have hRo : R'.1 ⊆ o.1 := subset_union_right
  have hol : o.1 ⊆ l.1 := union_subset_union_left _ (Ico_subset_Ico_right (by norm_num))
  have hor : o.1 ⊆ r.1 := union_subset_union_right _ (Ioc_subset_Ioc_left (by norm_num))
  have hml : m.1 ⊆ l.1 := by
    rintro x ((h | h) | h)
    · exact .inl ⟨h.1, by linarith [h.2]⟩
    · exact .inl ⟨by linarith [h.1], h.2⟩
    · exact .inr h
  have hmr : m.1 ⊆ r.1 := by
    rintro x ((h | h) | h)
    · exact .inl h
    · exact .inr ⟨h.1, by linarith [h.2]⟩
    · exact .inr ⟨by linarith [h.1], h.2⟩
  refine AbsoluteColimit.nonempty_isColimit_mapCocone _
    (o := ends o (.inl ⟨le_rfl, by norm_num⟩) (.inr ⟨by norm_num, le_rfl⟩)) ?_ ?_
    (m := ends m (.inl (.inl ⟨le_rfl, by norm_num⟩)) (.inr ⟨by norm_num, le_rfl⟩))
    (l := ends l (.inl ⟨le_rfl, by norm_num⟩) (.inr ⟨by norm_num, le_rfl⟩))
    (r := ends r (.inl ⟨le_rfl, by norm_num⟩) (.inr ⟨by norm_num, le_rfl⟩))
    (endsHom hml) (endsHom hol) (endsHom hmr) (endsHom hor) ?_ Φ
  · intro (x : Chains A M)
    obtain ⟨a, b, rfl⟩ := exists_add_eq hcov x
    obtain ⟨a, rfl⟩ := hlow (a := -1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) a
    obtain ⟨b, rfl⟩ := hup (a := -1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) b
    refine ⟨push A (incl hLo) a + push A (incl hRo) b, ?_⟩
    refine (map_add (push A (M.ofRestrict (M.preimageOpens f hf o))) _ _).trans ?_
    rw [push_ofRestrict_incl, push_ofRestrict_incl]
    exact (congrArg₂ (· + ·) (push_ofRestrict_incl _ a) (push_ofRestrict_incl _ b)).symm
  · intro U
    obtain ⟨t, ht, htU, -⟩ := gapStarts_nonempty U
    have ht₀ : -1 < t := lt_of_le_of_ne ht.1 fun h => htU (h ▸ U.property.1)
    have ht₁ : t < 1 := lt_of_le_of_ne ht.2 fun h => htU (h.symm ▸ U.property.2)
    let y := gap t t ht₀ le_rfl ht₁
    let z := gap (min t (-1 / 2)) (max t (1 / 2)) (lt_min ht₀ (by norm_num))
      ((min_le_left _ _).trans (le_max_left _ _)) (max_lt ht₁ (by norm_num))
    have hzy : z.1 ⊆ y.1 := union_subset_union (Ico_subset_Ico_right (min_le_left _ _))
      (Ioc_subset_Ioc_left (le_max_left _ _))
    refine ⟨ends y (.inl ⟨le_rfl, ht₀⟩) (.inr ⟨ht₁, le_rfl⟩), ends z
      (.inl ⟨le_rfl, lt_min ht₀ (by norm_num)⟩) (.inr ⟨max_lt ht₁ (by norm_num), le_rfl⟩),
      endsHom fun x hx => ?_, endsHom hzy, endsHom (union_subset_union
        (Ico_subset_Ico_right (min_le_right _ _)) (Ioc_subset_Ioc_left (le_max_right _ _))), ?_⟩
    · have hx' := U.obj.down.2.subset hx
      exact (lt_or_gt_of_ne fun h : x = t => htU (h ▸ hx)).imp (fun h => ⟨hx'.1, h⟩)
        fun h => ⟨h, hx'.2⟩
    · intro (x : Chains A (M.restrict (M.preimageOpens f hf y)))
      obtain ⟨a, b, rfl⟩ := exists_add_incl (U₁ := lower t ht₀ ht₁.le) (U₂ := upper t ht₀.le ht₁)
        (U := y) subset_union_left subset_union_right subset_rfl x
      obtain ⟨a, rfl⟩ := hlow (lt_min ht₀ (by norm_num)) (min_le_left t (-1 / 2)) ht₁.le a
      obtain ⟨b, rfl⟩ := hup ht₀.le (le_max_left t (1 / 2)) (max_lt ht₁ (by norm_num)) b
      refine ⟨push A (incl (U' := z) subset_union_left) a +
        push A (incl (U' := z) subset_union_right) b,
        (map_add (push A (incl hzy)) _ _).trans (congrArg₂ (· + ·) ?_ ?_)⟩
      · exact (push_incl_incl _ hzy a).trans (push_incl_incl _ _ a).symm
      · exact (push_incl_incl _ hzy b).trans (push_incl_incl _ _ b).symm
  · intro (y : Chains A (M.restrict (M.preimageOpens f hf o)))
      (y' : Chains A (M.restrict (M.preimageOpens f hf o))) h
    obtain ⟨a, b, rfl⟩ := exists_add_incl hLo hRo subset_rfl y
    obtain ⟨a', b', rfl⟩ := exists_add_incl hLo hRo subset_rfl y'
    have hLL : L'.1 ⊆ L.1 := Ico_subset_Ico_right (by norm_num)
    have hRR : R'.1 ⊆ R.1 := Ioc_subset_Ioc_left (by norm_num)
    have hKL : K.1 ⊆ L.1 := fun x hx => ⟨by linarith [hx.1], hx.2⟩
    have hKR : K.1 ⊆ R.1 := fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    have hN (z : M.restrict (M.preimageOpens f hf L)) (w : M.restrict (M.preimageOpens f hf R))
        (hzw : Surface.Hom.toContinuousMap (M.ofRestrict (M.preimageOpens f hf L)) z =
          Surface.Hom.toContinuousMap (M.ofRestrict (M.preimageOpens f hf R)) w) :
        ∃ n, Surface.Hom.toContinuousMap (incl (hf := hf) hKL) n = z ∧
          Surface.Hom.toContinuousMap (incl (hf := hf) hKR) n = w := by
      have hzw' : z.1 = w.1 := (M.toContinuousMap_ofRestrict _ z).symm.trans
        (hzw.trans (M.toContinuousMap_ofRestrict _ w))
      have hw : -1 / 2 < f z.1 := hzw' ▸ w.2.1
      exact ⟨⟨z.1, hw, z.2.2⟩, M.toContinuousMap_homOfLE _ _,
        (M.toContinuousMap_homOfLE _ _).trans (Subtype.ext hzw')⟩
    have hzero : push A (M.ofRestrict (M.preimageOpens f hf L)) (push A (incl hLL) (a - a')) +
        push A (M.ofRestrict (M.preimageOpens f hf R)) (push A (incl hRR) (b - b')) = 0 := by
      have h' : push A (M.ofRestrict (M.preimageOpens f hf o)) (push A (incl hLo) a +
          push A (incl hRo) b) = push A (M.ofRestrict (M.preimageOpens f hf o))
            (push A (incl hLo) a' + push A (incl hRo) b') := h
      simp only [map_add, push_ofRestrict_incl] at h'
      simp only [map_sub, push_ofRestrict_incl]
      rw [← sub_eq_zero] at h'
      rw [← h']
      abel
    obtain ⟨w, hw, hw'⟩ := exists_push_eq hcov hN hzero
    have hLl : L.1 ⊆ l.1 := subset_union_left
    have hRr : R.1 ⊆ r.1 := subset_union_right
    have hLm : L'.1 ⊆ m.1 := subset_union_left.trans subset_union_left
    have hKm : K.1 ⊆ m.1 := subset_union_right.trans subset_union_left
    have hRm : R'.1 ⊆ m.1 := subset_union_right
    refine ⟨push A (incl hLm) a' + push A (incl hKm) w + push A (incl hRm) b, ?_, ?_⟩
    · change push A (incl hml) (_ + _ + _) = push A (incl hol) (_ + _)
      have h₁ := push_incl_incl (hf := hf) hKL hLl w
      rw [hw, push_incl_incl, map_sub] at h₁
      simp only [map_add, push_incl_incl]
      rw [← h₁]
      abel
    · change push A (incl hmr) (_ + _ + _) = push A (incl hor) (_ + _)
      have h₁ := push_incl_incl (hf := hf) hKR hRr w
      rw [hw', ← map_neg, push_incl_incl, neg_sub, map_sub] at h₁
      simp only [map_add, push_incl_incl]
      rw [← h₁]
      abel

end Checks.CollarChains
