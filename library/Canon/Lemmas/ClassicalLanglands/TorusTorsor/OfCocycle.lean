import Canon.Lemmas.ClassicalLanglands.TorusTorsor.OpenGlue
import Canon.Lemmas.ClassicalLanglands.TorusTorsor.Translation
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.RelativeGluing
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Torsors from transition functions

For a covering family of open subsets `V`, closed under passing to smaller ones, and transition
functions `c(V', V) : V' → G` for `V' ≤ V` with `c(V'', V) = c(V', V) c(V'', V')`, the products
`V × G` glue to a torsor with a frame over each `V` whose changes are the `c`.

## Main results

* `AlgebraicGeometry.exists_torsor_of_cocycle`: the torsor and its frames.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace
open scoped MonObj

noncomputable section

namespace AlgebraicGeometry

variable {B : Scheme.{u}} {G X : Over B}

/-- The inclusion of a smaller open subscheme. -/
abbrev openIncl {V' V : X.left.Opens} (h : V' ≤ V) : openOver V' ⟶ openOver V :=
  Over.homMk (X.left.homOfLE h) (by simp [← Category.assoc])

/-- Including a smaller open subscheme and then into the scheme is the inclusion. -/
theorem openIncl_ι {V' V : X.left.Opens} (h : V' ≤ V) :
    openIncl h ≫ openι V = openι V' :=
  Over.OverMorphism.ext (X.left.homOfLE_ι h)

/-- Inclusions of open subschemes compose. -/
theorem openIncl_comp {V'' V' V : X.left.Opens} (h' : V'' ≤ V') (h : V' ≤ V) :
    openIncl h' ≫ openIncl h = openIncl (h'.trans h) :=
  openι_cancel (by rw [Category.assoc, openIncl_ι, openIncl_ι, openIncl_ι])

variable [GrpObj G]

/-- Multiplication on the left by a function to the group is a pullback over the base. -/
theorem isPullback_leftTranslate {V' V : Over B} (f : V' ⟶ V) (c : V' ⟶ G) :
    IsPullback (lift (fst V' G ≫ f) ((fst V' G ≫ c) * snd V' G)) (fst V' G) (fst V G) f := by
  refine ⟨⟨lift_fst _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift s.snd ((s.snd ≫ c)⁻¹ * (s.fst ≫ snd V G))) (fun s ↦ ?_) (fun s ↦ by simp)
    (fun s m h₁ h₂ ↦ ?_)⟩⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simpa [comp_lift_assoc] using s.condition.symm
    · simp [MonObj.comp_mul, ← Category.assoc]
  · refine CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₂) ?_
    simp [← h₁, ← h₂, MonObj.comp_mul, ← Category.assoc]

section Cover

variable (S : X.left.Opens → Prop)

/-- The open cover of `X` by the members of a covering family of opens. -/
def familyCover (hcov : ∀ x : X.left, ∃ V, x ∈ V ∧ S V) : X.left.OpenCover :=
  X.left.openCoverOfIsOpenCover (fun V : {V : X.left.Opens // S V} ↦ V.1)
    (eq_top_iff.2 fun x _ ↦
      let ⟨V, hxV, hV⟩ := hcov x
      Opens.mem_iSup.2 ⟨⟨V, hV⟩, hxV⟩)

instance (hcov : ∀ x : X.left, ∃ V, x ∈ V ∧ S V) : Preorder (familyCover S hcov).I₀ :=
  inferInstanceAs (Preorder {V : X.left.Opens // S V})

variable {S}

/-- A covering family of opens closed under passing to smaller ones is locally directed. -/
@[implicit_reducible]
def familyCoverDirected (hS : ∀ V' V, V' ≤ V → S V → S V')
    (hcov : ∀ x : X.left, ∃ V, x ∈ V ∧ S V) : (familyCover S hcov).LocallyDirected where
  trans {i j} h := X.left.homOfLE (leOfHom h : i.1 ≤ j.1)
  property_trans {i j} h :=
    inferInstanceAs (IsOpenImmersion (X.left.homOfLE (leOfHom h : i.1 ≤ j.1)))
  trans_id i := X.left.homOfLE_rfl i.1
  trans_comp {i j l} h h' := (X.left.homOfLE_homOfLE _ _).symm
  w {i j} h := X.left.homOfLE_ι _
  directed {i j} z := by
    let pi := pullback.fst ((familyCover S hcov).f i) ((familyCover S hcov).f j)
    let pj := pullback.snd ((familyCover S hcov).f i) ((familyCover S hcov).f j)
    let y := (pi ≫ (familyCover S hcov).f i) z
    have hy₁ : y ∈ i.1 := (pi z).2
    have hy₂ : y ∈ j.1 := by
      have e : y = (pj ≫ (familyCover S hcov).f j) z :=
        congrArg (fun f : pullback ((familyCover S hcov).f i) ((familyCover S hcov).f j) ⟶ X.left ↦
          f z) pullback.condition
      exact e ▸ (pj z).2
    refine ⟨(⟨i.1 ⊓ j.1, hS _ _ inf_le_left i.2⟩ : {V : X.left.Opens // S V}),
      homOfLE (show i.1 ⊓ j.1 ≤ i.1 from inf_le_left),
      homOfLE (show i.1 ⊓ j.1 ≤ j.1 from inf_le_right),
      ⟨y, hy₁, hy₂⟩, ?_⟩
    apply (pi ≫ (familyCover S hcov).f i).isOpenEmbedding.injective
    refine Eq.trans ?_ (rfl : y = _)
    exact congrArg (fun f : (i.1 ⊓ j.1).toScheme ⟶ X.left ↦ f ⟨y, hy₁, hy₂⟩)
      ((pullback.lift_fst_assoc _ _ _ _).trans (X.left.homOfLE_ι inf_le_left))

end Cover

section Charts

variable {S : X.left.Opens → Prop} (hS : ∀ V' V, V' ≤ V → S V → S V')
  (hcov : ∀ x : X.left, ∃ V, x ∈ V ∧ S V)
  (c : ∀ {V' V : X.left.Opens}, V' ≤ V → S V → (openOver V' ⟶ G))
  (hc : ∀ {V'' V' V : X.left.Opens} (h' : V'' ≤ V') (h : V' ≤ V) (hV : S V),
    c (h'.trans h) hV = (openIncl h' ≫ c h hV) * c h' (hS _ _ h hV))

/-- The change of charts between two members of a covering family. -/
def chartMap {i j : {V : X.left.Opens // S V}} (h : i.1 ≤ j.1) :
    openOver i.1 ⊗ G ⟶ openOver j.1 ⊗ G :=
  lift (fst _ G ≫ openIncl h) ((fst _ G ≫ c h j.2) * snd _ G)

include hc in
/-- The transition function of an open subset with itself is trivial. -/
theorem transition_refl {V : X.left.Opens} (hV : S V) : c (le_refl V) hV = 1 := by
  have e : openIncl (le_refl V) = 𝟙 (openOver V) :=
    openι_cancel (by rw [openIncl_ι, Category.id_comp])
  have := hc (le_refl V) (le_refl V) hV
  rw [e, Category.id_comp] at this
  exact left_eq_mul.1 this

include hc in
/-- The change from a chart to itself is the identity. -/
theorem chartMap_refl (i : {V : X.left.Opens // S V}) : chartMap c (le_refl i.1) = 𝟙 _ := by
  have e : openIncl (le_refl i.1) = 𝟙 (openOver i.1) :=
    openι_cancel (by rw [openIncl_ι, Category.id_comp])
  rw [chartMap, transition_refl hS c hc i.2, e]
  simp

include hc in
/-- Changes of charts compose. -/
theorem chartMap_comp {i j l : {V : X.left.Opens // S V}} (h : i.1 ≤ j.1) (h' : j.1 ≤ l.1) :
    chartMap c (h.trans h') = chartMap c h ≫ chartMap c h' := by
  simp only [chartMap, comp_lift, MonObj.comp_mul, ← Category.assoc, lift_fst, lift_snd]
  rw [hc h h' l.2, MonObj.comp_mul, Category.assoc, openIncl_comp, Category.assoc, mul_assoc]

/-- The relative gluing datum of the products `V × G`. -/
def chartData :
    letI := familyCoverDirected hS hcov
    (familyCover S hcov).RelativeGluingData :=
  letI := familyCoverDirected hS hcov
  { functor :=
      { obj := fun i ↦ (openOver i.1 ⊗ G).left
        map := fun h ↦ (chartMap c (leOfHom h)).left
        map_id := fun i ↦ congrArg (fun f ↦ f.left) (chartMap_refl hS c hc i)
        map_comp := fun h h' ↦
          congrArg (fun f ↦ f.left) (chartMap_comp hS c hc (leOfHom h) (leOfHom h')) }
    natTrans :=
      { app := fun i ↦ (fst (openOver i.1) G).left
        naturality := fun _ _ h ↦
          congrArg (fun f ↦ f.left) (lift_fst (fst _ G ≫ openIncl (leOfHom h)) _) }
    equifibered := fun {_ j} h ↦
      (isPullback_leftTranslate (openIncl (leOfHom h)) (c (leOfHom h) j.2)).map (Over.forget B) }

include hS hcov hc in
/-- **Gluing the products `V × G`** along transition functions. -/
theorem exists_charts_of_cocycle :
    ∃ (P : Over B) (π : P ⟶ X) (e : ∀ i : {V : X.left.Opens // S V}, openOver i.1 ⊗ G ⟶ P),
      (∀ i : {V : X.left.Opens // S V}, IsPullback (fst (openOver i.1) G) (e i) (openι i.1) π) ∧
      ∀ {i j : {V : X.left.Opens // S V}} (h : i.1 ≤ j.1), chartMap c h ≫ e j = e i := by
  let _ : (familyCover S hcov).LocallyDirected := familyCoverDirected hS hcov
  have : Small.{u} (familyCover S hcov).I₀ :=
    inferInstanceAs (Small.{u} {V : X.left.Opens // S V})
  have : Quiver.IsThin (familyCover S hcov).I₀ := inferInstance
  let P : Over B := Over.mk ((chartData hS hcov c hc).toBase ≫ X.hom)
  let π : P ⟶ X := Over.homMk (chartData hS hcov c hc).toBase rfl
  let e (i : {V : X.left.Opens // S V}) : openOver i.1 ⊗ G ⟶ P :=
    Over.homMk (colimit.ι (chartData hS hcov c hc).functor i) (by
      refine (Category.assoc _ _ _).symm.trans ?_
      exact (congrArg (· ≫ X.hom) ((chartData hS hcov c hc).ι_toBase i)).trans
        ((Category.assoc _ _ _).trans (Over.w (fst (openOver i.1) G))))
  refine ⟨P, π, e, fun i ↦ IsPullback.of_map (Over.forget B)
    (Over.OverMorphism.ext ((chartData hS hcov c hc).ι_toBase i).symm)
    ((chartData hS hcov c hc).isPullback_natTrans_ι_toBase i), fun {i j} h ↦ ?_⟩
  exact Over.OverMorphism.ext
    (colimit.w (chartData hS hcov c hc).functor (homOfLE (show i ≤ j from h)))

end Charts

section FromCharts

variable {S : X.left.Opens → Prop} {P : Over B} {π : P ⟶ X}
  {e : ∀ i : {V : X.left.Opens // S V}, openOver i.1 ⊗ G ⟶ P}
  {c : ∀ {V' V : X.left.Opens}, V' ≤ V → S V → (openOver V' ⟶ G)}
  (he : ∀ i : {V : X.left.Opens // S V}, IsPullback (fst (openOver i.1) G) (e i) (openι i.1) π)
  (hS : ∀ V' V, V' ≤ V → S V → S V') (hcov : ∀ x : X.left, ∃ V, x ∈ V ∧ S V)
  (htr : ∀ {i j : {V : X.left.Opens // S V}} (h : i.1 ≤ j.1), chartMap c h ≫ e j = e i)

include hcov in
/-- A covering family is an open cover. -/
theorem isOpenCover_family : IsOpenCover fun i : {V : X.left.Opens // S V} ↦ i.1 :=
  eq_top_iff.2 fun x _ ↦
    let ⟨V, hxV, hV⟩ := hcov x
    Opens.mem_iSup.2 ⟨⟨V, hV⟩, hxV⟩

include hcov in
/-- The preimages of the family cover. -/
theorem isOpenCover_preimage {Z : Over B} (p : Z ⟶ X) :
    IsOpenCover fun i : {V : X.left.Opens // S V} ↦ p.left ⁻¹ᵁ i.1 :=
  (isOpenCover_family hcov).comap p.left.base.hom

omit [GrpObj G] in
/-- A morphism over `p` lands in an open preimage. -/
theorem exists_lift_preimage {Z : Over B} (p : Z ⟶ X) (V : X.left.Opens) :
    ∃ q : openOver (p.left ⁻¹ᵁ V) ⟶ openOver V, q ≫ openι V = openι (p.left ⁻¹ᵁ V) ≫ p :=
  (openOver_lift V (openι (p.left ⁻¹ᵁ V) ≫ p) (by rintro _ ⟨z, rfl⟩; exact z.2)).exists

include hcov in
/-- Morphisms agreeing over each member of the family are equal. -/
theorem hom_ext_family {Z Y : Over B} {f f' : Z ⟶ Y} (p : Z ⟶ X)
    (h : ∀ (i : {V : X.left.Opens // S V}),
      openι (p.left ⁻¹ᵁ i.1) ≫ f = openι (p.left ⁻¹ᵁ i.1) ≫ f') : f = f' :=
  openOver_hom_ext (isOpenCover_preimage hcov p) h

include he hS htr in
/-- Two charts of a point differ by a change of charts. -/
theorem exists_change_of_charts (i j : {V : X.left.Opens // S V}) {Z : Over B}
    (a : Z ⟶ openOver i.1 ⊗ G) (b : Z ⟶ openOver j.1 ⊗ G) (hab : a ≫ e i = b ≫ e j) :
    ∃ (l : {V : X.left.Opens // S V}) (h₁ : l.1 ≤ i.1) (h₂ : l.1 ≤ j.1)
      (q : Z ⟶ openOver l.1 ⊗ G), a = q ≫ chartMap c h₁ ∧ b = q ≫ chartMap c h₂ := by
  let l : {V : X.left.Opens // S V} := ⟨i.1 ⊓ j.1, hS _ _ inf_le_left i.2⟩
  have h₁ : a ≫ fst _ G ≫ openι i.1 = b ≫ fst _ G ≫ openι j.1 := by
    rw [(he i).w, (he j).w, reassoc_of% hab]
  obtain ⟨z, hz, -⟩ := openOver_lift l.1 (a ≫ fst _ G ≫ openι i.1) (by
    rintro _ ⟨t, rfl⟩
    refine ⟨((a ≫ fst _ G).left t).2, ?_⟩
    rw [h₁]
    exact ((b ≫ fst _ G).left t).2)
  refine ⟨l, inf_le_left, inf_le_right,
    (he l).lift z (a ≫ e i) (by rw [hz, Category.assoc, (he i).w]), (he i).hom_ext ?_ ?_,
    (he j).hom_ext ?_ ?_⟩
  · refine openι_cancel ?_
    simp only [chartMap, Category.assoc, lift_fst_assoc, openIncl_ι]
    rw [(he l).lift_fst_assoc, hz]
  · rw [Category.assoc, htr, (he l).lift_snd]
  · refine openι_cancel ?_
    simp only [chartMap, Category.assoc, lift_fst_assoc, openIncl_ι]
    rw [(he l).lift_fst_assoc, hz, h₁]
  · rw [Category.assoc, htr, (he l).lift_snd, hab]

/-- Right multiplication in a chart. -/
def chartAct (i : {V : X.left.Opens // S V}) {Z : Over B} (x : Z ⟶ openOver i.1 ⊗ G)
    (g : Z ⟶ G) : Z ⟶ P :=
  lift (x ≫ fst _ G) ((x ≫ snd _ G) * g) ≫ e i

include he hS htr in
/-- Right multiplication does not depend on the chart. -/
theorem chartAct_eq {i j : {V : X.left.Opens // S V}} {Z : Over B}
    (x : Z ⟶ openOver i.1 ⊗ G) (y : Z ⟶ openOver j.1 ⊗ G) (g : Z ⟶ G)
    (hxy : x ≫ e i = y ≫ e j) : chartAct (e := e) i x g = chartAct (e := e) j y g := by
  obtain ⟨l, h₁, h₂, q, rfl, rfl⟩ := exists_change_of_charts he hS htr i j x y hxy
  have key : ∀ {n : {V : X.left.Opens // S V}} (h : l.1 ≤ n.1),
      lift ((q ≫ chartMap c h) ≫ fst _ G) (((q ≫ chartMap c h) ≫ snd _ G) * g) =
        lift (q ≫ fst _ G) ((q ≫ snd _ G) * g) ≫ chartMap c h := fun h ↦ by
    simp only [chartMap, comp_lift, MonObj.comp_mul, lift_fst, lift_snd]
    simp only [← Category.assoc, lift_fst]
    rw [mul_assoc]
  rw [chartAct, chartAct, key, key, Category.assoc, Category.assoc, htr, htr]

include he hS htr hcov in
/-- The action glued from the right multiplications in the charts. -/
theorem exists_action_of_charts :
    ∃ act : P ⊗ G ⟶ P, act ≫ π = fst P G ≫ π ∧
      ∀ (i : {V : X.left.Opens // S V}) (Z : Over B) (x : Z ⟶ openOver i.1 ⊗ G) (g : Z ⟶ G),
        lift (x ≫ e i) g ≫ act = chartAct (e := e) i x g := by
  choose a ha using fun i : {V : X.left.Opens // S V} ↦ exists_lift_preimage (fst P G ≫ π) i.1
  let W : {V : X.left.Opens // S V} → (P ⊗ G).left.Opens := fun i ↦ (fst P G ≫ π).left ⁻¹ᵁ i.1
  let b (i : {V : X.left.Opens // S V}) : openOver (W i) ⟶ openOver i.1 ⊗ G :=
    (he i).lift (a i) (openι (W i) ≫ fst P G) (by rw [ha, Category.assoc])
  have hb : ∀ i, b i ≫ e i = openι (W i) ≫ fst P G := fun i ↦ (he i).lift_snd _ _ _
  obtain ⟨act, hact, -⟩ := existsUnique_openOver_glue (U := W)
    (isOpenCover_preimage hcov (fst P G ≫ π))
    (fun i ↦ chartAct (e := e) i (b i) (openι (W i) ≫ snd P G)) (fun i j Z x y hxy ↦ by
      simp only [chartAct]
      rw [comp_lift_assoc, comp_lift_assoc, MonObj.comp_mul, MonObj.comp_mul, reassoc_of% hxy,
        ← Category.assoc x, ← Category.assoc x, ← Category.assoc y, ← Category.assoc y]
      refine chartAct_eq he hS htr (x ≫ b i) (y ≫ b j) _ ?_
      rw [Category.assoc, hb, Category.assoc, hb]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst P G) hxy).trans
        (Category.assoc _ _ _)))
  refine ⟨act, hom_ext_family hcov (fst P G ≫ π) fun i ↦ ?_, fun i Z x g ↦ ?_⟩
  · rw [← Category.assoc, hact, chartAct, Category.assoc, ← (he i).w, lift_fst_assoc,
      Category.assoc, (he i).lift_fst_assoc, ha]
  · obtain ⟨r, hr, -⟩ := openOver_lift (W i) (lift (x ≫ e i) g) (by
      rintro _ ⟨t, rfl⟩
      have e' : lift (x ≫ e i) g ≫ fst P G ≫ π = x ≫ fst _ G ≫ openι i.1 := by
        rw [lift_fst_assoc, Category.assoc, (he i).w]
      show (fst P G ≫ π).left ((lift (x ≫ e i) g).left t) ∈ i.1
      rw [show (fst P G ≫ π).left ((lift (x ≫ e i) g).left t) =
        (x ≫ fst _ G ≫ openι i.1).left t from congrArg (fun f : Z ⟶ X ↦ f.left t) e']
      exact ((x ≫ fst _ G).left t).2)
    have hrb : r ≫ b i = x := (he i).hom_ext (openι_cancel (by
        rw [Category.assoc, Category.assoc, (he i).lift_fst_assoc, ha, reassoc_of% hr,
          lift_fst_assoc, Category.assoc, Category.assoc, (he i).w]))
      (by rw [Category.assoc, hb, reassoc_of% hr, lift_fst])
    rw [← hr, Category.assoc, hact, chartAct, chartAct, comp_lift_assoc, MonObj.comp_mul,
      ← Category.assoc r, ← Category.assoc r, ← Category.assoc r, hrb, hr, lift_snd]

variable {act : P ⊗ G ⟶ P}
  (hact : ∀ (i : {V : X.left.Opens // S V}) (Z : Over B) (x : Z ⟶ openOver i.1 ⊗ G) (g : Z ⟶ G),
    lift (x ≫ e i) g ≫ act = chartAct (e := e) i x g)

include he hact in
/-- Two points in a chart differ by exactly one element. -/
theorem chart_act_eq_iff (i : {V : X.left.Opens // S V}) {Z : Over B}
    (x y : Z ⟶ openOver i.1 ⊗ G) (hxy : x ≫ fst _ G = y ≫ fst _ G) (g : Z ⟶ G) :
    lift (x ≫ e i) g ≫ act = y ≫ e i ↔ g = (x ≫ snd _ G)⁻¹ * (y ≫ snd _ G) := by
  rw [hact, chartAct]
  constructor
  · intro h
    have : lift (x ≫ fst _ G) ((x ≫ snd _ G) * g) = y := by
      refine (he i).hom_ext ?_ h
      rw [lift_fst, hxy]
    rw [← this, lift_snd, inv_mul_cancel_left]
  · rintro rfl
    rw [mul_inv_cancel_left, hxy, ← comp_lift, lift_fst_snd, Category.comp_id]

include he hcov hact in
/-- Two points over the same point of the base differ by exactly one element. -/
theorem existsUnique_act_eq {Z : Over B} (x y : Z ⟶ P) (hxy : x ≫ π = y ≫ π) :
    ∃! g : Z ⟶ G, lift x g ≫ act = y := by
  choose q hq using fun i : {V : X.left.Opens // S V} ↦ exists_lift_preimage (x ≫ π) i.1
  have hx' : ∀ i, q i ≫ openι i.1 = (openι ((x ≫ π).left ⁻¹ᵁ i.1) ≫ x) ≫ π := fun i ↦ by
    rw [hq, Category.assoc]
  have hy' : ∀ i, q i ≫ openι i.1 = (openι ((x ≫ π).left ⁻¹ᵁ i.1) ≫ y) ≫ π := fun i ↦ by
    rw [hq, Category.assoc, hxy]
  let u i := (he i).lift (q i) _ (hx' i)
  let v i := (he i).lift (q i) _ (hy' i)
  have hu : ∀ i, u i ≫ e i = openι ((x ≫ π).left ⁻¹ᵁ i.1) ≫ x := fun i ↦ (he i).lift_snd _ _ _
  have hv : ∀ i, v i ≫ e i = openι ((x ≫ π).left ⁻¹ᵁ i.1) ≫ y := fun i ↦ (he i).lift_snd _ _ _
  have hfst : ∀ i, u i ≫ fst _ G = v i ≫ fst _ G := fun i ↦
    ((he i).lift_fst _ _ _).trans ((he i).lift_fst _ _ _).symm
  obtain ⟨g, hg, -⟩ := existsUnique_openOver_glue
    (isOpenCover_preimage hcov (x ≫ π))
    (fun i ↦ (u i ≫ snd _ G)⁻¹ * (v i ≫ snd _ G)) (fun i j Z' r s hrs ↦ by
      have key : ∀ (l : {V : X.left.Opens // S V}) (r : Z' ⟶ openOver ((x ≫ π).left ⁻¹ᵁ l.1)),
          lift (r ≫ openι _ ≫ x) (r ≫ ((u l ≫ snd _ G)⁻¹ * (v l ≫ snd _ G))) ≫ act =
            r ≫ openι _ ≫ y := fun l r ↦ by
        rw [← comp_lift_assoc, ← hu, (chart_act_eq_iff he hact l (u l) (v l) (hfst l) _).2 rfl,
          hv]
      have ki := key i r
      rw [show r ≫ openι _ ≫ x = (r ≫ u i) ≫ e i by rw [Category.assoc, hu],
        show r ≫ openι _ ≫ y = (r ≫ v i) ≫ e i by rw [Category.assoc, hv]] at ki
      have kj := key j s
      rw [← reassoc_of% hrs, ← reassoc_of% hrs,
        show r ≫ openι _ ≫ x = (r ≫ u i) ≫ e i by rw [Category.assoc, hu],
        show r ≫ openι _ ≫ y = (r ≫ v i) ≫ e i by rw [Category.assoc, hv]] at kj
      have hrf : (r ≫ u i) ≫ fst _ G = (r ≫ v i) ≫ fst _ G := by
        rw [Category.assoc, hfst, Category.assoc]
      exact ((chart_act_eq_iff he hact i _ _ hrf _).1 ki).trans
        ((chart_act_eq_iff he hact i _ _ hrf _).1 kj).symm)
  refine ⟨g, hom_ext_family hcov (x ≫ π) fun i ↦ ?_,
    fun g' hg' ↦ hom_ext_family hcov (x ≫ π) fun i ↦ ?_⟩
  · rw [comp_lift_assoc, hg, ← hu, ← hv]
    exact (chart_act_eq_iff he hact i (u i) (v i) (hfst i) _).2 rfl
  · rw [hg]
    refine (chart_act_eq_iff he hact i (u i) (v i) (hfst i) _).1 ?_
    rw [hu, hv, ← comp_lift_assoc, hg']

end FromCharts

/-- **Torsors from cocycles**: transition functions of a covering family of opens come from a
torsor with a frame over each member. -/
theorem exists_torsor_of_cocycle [Flat G.hom] [LocallyOfFinitePresentation G.hom]
    (S : X.left.Opens → Prop) (hS : ∀ V' V, V' ≤ V → S V → S V')
    (hcov : ∀ x : X.left, ∃ V, x ∈ V ∧ S V)
    (c : ∀ {V' V : X.left.Opens}, V' ≤ V → S V → (openOver V' ⟶ G))
    (hc : ∀ {V'' V' V : X.left.Opens} (h' : V'' ≤ V') (h : V' ≤ V) (hV : S V),
      c (h'.trans h) hV = (openIncl h' ≫ c h hV) * c h' (hS _ _ h hV)) :
    ∃ (P : Over B) (π : P ⟶ X) (_ : RightActObj G P),
      IsPullback (RightActObj.act (M := G) (X := P)) (fst P G) π π ∧ Flat π.left ∧
      Surjective π.left ∧ LocallyOfFinitePresentation π.left ∧
      ∃ σ : ∀ {V : X.left.Opens}, S V → (openOver V ⟶ P), (∀ {V} (hV : S V), σ hV ≫ π = openι V) ∧
        ∀ {V' V : X.left.Opens} (h : V' ≤ V) (hV : S V),
          lift (openIncl h ≫ σ hV) (c h hV) ≫ RightActObj.act = σ (hS _ _ h hV) := by
  obtain ⟨P, π, e, he, htr⟩ := exists_charts_of_cocycle hS hcov c hc
  obtain ⟨act, hπ, hact⟩ := exists_action_of_charts he hS hcov htr
  have chart : ∀ {Z : Over B} (x : Z ⟶ P) (i : {V : X.left.Opens // S V}),
      ∃ y : openOver ((x ≫ π).left ⁻¹ᵁ i.1) ⟶ openOver i.1 ⊗ G,
        y ≫ e i = openι _ ≫ x := fun x i ↦ by
    obtain ⟨q, hq⟩ := exists_lift_preimage (x ≫ π) i.1
    exact ⟨(he i).lift q _ (hq.trans (Category.assoc _ _ _).symm), (he i).lift_snd _ _ _⟩
  let inst : RightActObj G P :=
    { act := act
      act_one := fun x ↦ hom_ext_family hcov (x ≫ π) fun i ↦ by
        obtain ⟨y, hy⟩ := chart x i
        rw [comp_lift_assoc, MonObj.comp_one, ← hy, hact, chartAct, mul_one, ← comp_lift,
          lift_fst_snd, Category.comp_id]
      act_mul := fun x g h ↦ hom_ext_family hcov (x ≫ π) fun i ↦ by
        obtain ⟨y, hy⟩ := chart x i
        simp only [comp_lift_assoc, MonObj.comp_mul, ← hy, hact, chartAct]
        rw [lift_fst, lift_snd, mul_assoc] }
  have huniq {Z : Over B} (x y : Z ⟶ P) (h : x ≫ π = y ≫ π) :=
    existsUnique_act_eq he hcov hact x y h
  have hU := isOpenCover_family hcov
  have hlocal : ∀ (Q : MorphismProperty Scheme) [IsZariskiLocalAtTarget Q],
      (∀ i : {V : X.left.Opens // S V}, Q (fst (openOver i.1) G).left) → Q π.left := by
    intro Q _ h
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := Q) (X.left.openCoverOfIsOpenCover _ hU)]
    intro i
    change Q (pullback.snd π.left _)
    have hp := ((he i).map (Over.forget B)).flip
    refine (Q.arrow_mk_iso_iff ?_).2 (h i)
    exact Arrow.isoMk hp.isoPullback.symm (Iso.refl _)
      (((Iso.inv_comp_eq hp.isoPullback).2 hp.isoPullback_hom_snd.symm).trans
        (Category.comp_id _).symm)
  refine ⟨P, π, inst, ⟨⟨hπ⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s ↦ lift s.snd (huniq s.snd s.fst s.condition.symm).choose)
      (fun s ↦ (huniq s.snd s.fst s.condition.symm).choose_spec.1) (fun s ↦ by simp)
      (fun s r h₁ h₂ ↦ ?_)⟩⟩, ?_, ?_, ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ (by simpa using h₂) ?_
    rw [lift_snd]
    refine (huniq s.snd s.fst s.condition.symm).choose_spec.2 _ ?_
    change lift s.snd (r ≫ snd P G) ≫ act = _
    rw [show lift s.snd (r ≫ snd P G) = r from
      CartesianMonoidalCategory.hom_ext _ _ (by simp [h₂]) (by simp)]
    exact h₁
  · have : IsZariskiLocalAtTarget (@Flat : MorphismProperty Scheme.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @Flat)
    exact hlocal (@Flat : MorphismProperty Scheme.{u}) fun i ↦ by rw [Over.fst_left]; infer_instance
  · refine hlocal (@Surjective : MorphismProperty Scheme.{u}) fun i ↦ ?_
    have : Surjective ((lift (𝟙 (openOver i.1)) (toUnit _ ≫ η[G])).left ≫
        (fst (openOver i.1) G).left) := by
      rw [← Over.comp_left, lift_fst]
      exact inferInstanceAs (Surjective (𝟙 (openOver i.1).left))
    exact Surjective.of_comp (lift (𝟙 (openOver i.1)) (toUnit _ ≫ η[G])).left _
  · have : IsZariskiLocalAtTarget (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @LocallyOfFinitePresentation)
    exact hlocal (@LocallyOfFinitePresentation : MorphismProperty Scheme.{u}) fun i ↦ by
      rw [Over.fst_left]; infer_instance
  refine ⟨fun {V} hV ↦ lift (𝟙 _) 1 ≫ e ⟨V, hV⟩, fun {V} hV ↦ ?_, fun {V' V} h hV ↦ ?_⟩
  · rw [Category.assoc, ← (he ⟨V, hV⟩).w, lift_fst_assoc, Category.id_comp]
  · change lift (openIncl h ≫ lift (𝟙 _) 1 ≫ e ⟨V, hV⟩) _ ≫ act = _
    rw [← Category.assoc]
    refine (hact ⟨V, hV⟩ _ _ _).trans ?_
    dsimp only
    rw [chartAct, ← htr (i := ⟨V', hS _ _ h hV⟩) (j := ⟨V, hV⟩) h]
    refine Eq.trans ?_ (Category.assoc _ _ _)
    congr 1
    simp [chartMap, comp_lift, MonObj.comp_mul, ← Category.assoc]

end AlgebraicGeometry
