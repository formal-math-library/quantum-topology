import Canon.DefectTQFT.RTDefect.PointLabels
import Canon.Lemmas.FurtherTheory.RTDefect.DrawnPoints
import Canon.Lemmas.FurtherTheory.RTDefect.GradedWall
import Canon.Lemmas.FurtherTheory.RTDefect.OrientedWalls
import Canon.Lemmas.FurtherTheory.RTDefect.ParallelLines
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Labels
import Canon.Lemmas.FurtherNotions.RTDefect.LoopLabels
import Canon.Lemmas.FurtherNotions.RTDefect.MarkOrder
import Canon.Lemmas.FurtherNotions.RTDefect.MarkRegions
import Canon.Lemmas.FurtherNotions.RTDefect.OneMark
import Canon.Lemmas.FurtherNotions.RTDefect.PushedPoint
import Canon.Lemmas.FurtherNotions.RTDefect.StateProjection
import Canon.Lemmas.FurtherNotions.RTDefect.StrandProjection
import Canon.Lemmas.AdditionalLemmas.RTDefect.LineCylinder
import Canon.DefectTQFT.RTDefect.PointLabels.Witnesses.Equators

/-!
# Tests for the labels of points
-/

noncomputable section

universe v

namespace DefectTQFT.RTDefect

open CategoryTheory MonoidalCategory TensorCat MonObj FurtherTheory.RTDefect FurtherNotions.RTDefect

section Equator

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ} (hd : IsEquator d left right back)

include hd

/-- The ends of the equator and the punctures are different points of it. -/
theorem nodup_circle : (left :: d.marks true ++ right :: (d.marks false).reverse).Nodup :=
  hd.equatorialSphere.nodup_circle

/-- If there are no punctures in one row, the equator begins and ends in the same region. -/
theorem label_left_eq_label_right {b : Bool} (h : d.marks b = []) :
    d.sphere.label {left} = d.sphere.label {right} := by
  have key {u w : ℕ} (hu : u ∈ [left, right]) (hw : w ∈ [left, right])
      (huw : ∃ c, d.sphere.label {u, w} = some ⟨3, c⟩) :
      d.sphere.label {u} = d.sphere.label {w} := by
    obtain ⟨_, hT, hS⟩ := d.mem_defectSpheres
    have hF := StratifiedComplex.frontier_of_isModelledAt (higherData P E).exists_isDefectSphere
      d.sphere (isModelledAt_of_isDefectSphere hT hS)
    obtain ⟨c, hc⟩ := huw
    have h {v : ℕ} (hv : v ∈ [left, right]) (hs : {v} ⊆ ({u, w} : Finset ℕ)) :
        d.sphere.label {v} = some ⟨3, c⟩ := by
      obtain ⟨c', hc'⟩ := hd.2.1 v hv
      exact hc'.trans (congrArg some ((hF hc hs hc').resolve_right (lt_irrefl 3)))
    rw [h hu (by simp), h hw (by simp)]
  cases b
  · exact (key (by simp) (by simp) (exists_region_of_infix hd.equatorialSphere false
      (u := left) (w := right) ⟨[], [], by simp [h]⟩))
  · exact (key (by simp) (by simp) (exists_region_of_infix hd.equatorialSphere true
      (u := left) (w := right) ⟨[], [], by simp [h]⟩))

/-- On the right of a puncture on a line the equator runs in the first region of the line, and on
the left in the region that follows the walls behind the equator. -/
theorem regions_beside_line (b : Bool) (i : Fin (d.marks b).length) (y : LineLabel P E)
    (hy : d.sphere.label {(d.marks b)[i]} = some ⟨1, y⟩) :
    ∃ l, [l, (d.marks b)[i], d.tangent b i] <:+: left :: d.marks b ++ [right] ∧
      d.sphere.label {(d.marks b)[i], d.tangent b i} = some ⟨3, y.region 0⟩ ∧
      d.sphere.label {(d.marks b)[i], l} =
        some ⟨3, y.region (Fin.ofNat _ (min (back b i) y.size))⟩ := by
  have h := regions_of_mark hd.equatorialSphere b i
  obtain ⟨hR, hX⟩ := exists_strand_line d b i hy
  have hl : (d.around b i).length = y.size := by
    have h := (d.isPuncture b i).label_ends.length_eq
    rw [hX] at h
    exact h.trans List.length_ofFn
  rw [hX] at h
  obtain ⟨l, h₁, h₂, h₃⟩ := h
  have hn : (hd.equatorialSphere.next b i true).length = min (back b i) y.size :=
    hl ▸ List.length_take
  exact ⟨l, h₁, h₂, h₃.trans (hn ▸ rfl)⟩

/-- Where the equator meets a wall, the region on its right is the one into which the tangent vector
points.  On the left there is the other one if one end of the wall is behind the equator. -/
theorem regions_beside_wall (b : Bool) (i : Fin (d.marks b).length) {w : WallLabel P}
    (hw : d.sphere.label {(d.marks b)[i]} = some ⟨2, w⟩) :
    ∃ hR s l, d.strand b i = .inr (⟨w, hR⟩, s) ∧
      [l, (d.marks b)[i], d.tangent b i] <:+: left :: d.marks b ++ [right] ∧
      d.sphere.label {(d.marks b)[i], d.tangent b i} =
        some ⟨3, if s = 1 then w.target else w.source⟩ ∧
      d.sphere.label {(d.marks b)[i], l} =
        some ⟨3, if s = 1 ↔ back b i = 1 then w.source else w.target⟩ := by
  obtain ⟨l, hlr, hr, hl⟩ := regions_of_mark hd.equatorialSphere b i
  obtain ⟨hR, s, hX⟩ := exists_strand_wall d b i hw
  have h2 : (d.around b i).length = 2 := by
    have h := (d.isPuncture b i).label_ends.length_eq
    rw [hX] at h
    exact h
  rw [hX] at hr hl
  have hn : (hd.equatorialSphere.next b i true).length = 1 ↔ back b i = 1 := by
    have : (hd.equatorialSphere.next b i true).length = min (back b i) 2 := h2 ▸ List.length_take
    omega
  refine ⟨hR, s, l, hX, hlr, hr.trans ?_, hl.trans (congrArg (fun r : ι => some
    (⟨3, r⟩ : Σ i, HigherLabel P E i)) (if_congr (iff_congr Iff.rfl hn) rfl rfl))⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp [strandRegion]

/-- **The equator does not matter.**  All equators of a surface give the same labels. -/
theorem exists_label_iff_of_isEquator {left' right' : ℕ}
    {back' : ∀ b, Fin (d.marks b).length → ℕ} (hd' : IsEquator d left' right' back')
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    (∃ x : PointLabel hd, x.hom = f) ↔ ∃ x : PointLabel hd', x.hom = f := by
  constructor <;> rintro ⟨x, rfl⟩
  exacts [exists_label_of_isEquator hd hd' x, exists_label_of_isEquator hd' hd x]

end Equator

section General

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The labels of the strata in which the punctures of a row lie, from the left. -/
def markLabels (d : SphereDrawing P E) (b : Bool) : List (Option (Σ i, HigherLabel P E i)) :=
  (d.marks b).map fun v => d.sphere.label {v}

/-- The vector space that the labels of a point span. -/
def labelSpace (d : EquatorialSphere P E) :
    Submodule k (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)) :=
  .span k (Set.range fun x : PointLabel d.isEquator => x.hom)

/-- The labels are the vectors of this space. -/
theorem mem_labelSpace_iff {d : EquatorialSphere P E}
    {f : orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)} :
    f ∈ labelSpace d ↔ ∃ x : PointLabel d.isEquator, x.hom = f := by
  obtain ⟨L, h⟩ := exists_submodule_label d
  exact (Submodule.ext_iff.1 ((congrArg (Submodule.span k) (Set.ext fun f => (h f).symm)).trans
    (Submodule.span_eq L)) f).trans (h f)

/-- The cylinder over the sphere adds the strands along all pieces of the walls, one after the other
in any order.  It is a projection of the space of the sphere with its punctures to the labels. -/
theorem isProj_prod_strands (d : EquatorialSphere P E) :
    (∃ ps : List (Module.End k (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))),
      ∀ p, p ∈ ps ↔ IsPieceStrand d p) ∧
    ∀ ps : List (Module.End k (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))),
      (∀ p, p ∈ ps ↔ IsPieceStrand d p) → LinearMap.IsProj (labelSpace d) ps.prod := by
  refine ⟨⟨(finite_isPieceStrand d).toFinset.toList, by simp⟩, fun ps h => ?_⟩
  obtain ⟨h₁, h₂⟩ := prod_isPieceStrand h
  have key (f) : f ∈ labelSpace d ↔ f ∈ LinearMap.range ps.prod :=
    mem_labelSpace_iff.trans (exists_label_iff_strand.trans (h₂ f).symm)
  exact ⟨fun f => (key _).2 ⟨f, rfl⟩, fun f hf => by
    obtain ⟨g, rfl⟩ := (key f).1 hf
    exact LinearMap.congr_fun h₁ g⟩

open ComonObj Obj in
attribute [local instance] Functor.obj.instComonObj in
/-- No strand along a piece of a wall changes the morphism `f`. -/
def IsFixed (d : EquatorialSphere P E)
    (f : orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)) : Prop :=
  ∀ b c i j l (m n u t : ℕ) w s a a', (d.around b i)[m]? = some u → (d.around c j)[n]? = some t →
    (d.strand b i).actions[m]? = some ⟨w, if b then -1 else 1, a⟩ →
    (d.strand c j).actions[n]? = some ⟨w, s, a'⟩ →
    IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l → [(d.marks b)[i], u] <+: l →
    [(d.marks c)[j], t] <+: l.reverse →
    alongWall (X := d.obj) (regionProduct E d.regions).twist
      (η ≫ Δ[(wallFunctor P E _ w.2.1 w.2.2).obj w.1.surface.obj]) (d.back b i) m n b c i j a a' f =
        f

/-- The labels are the morphisms that no strand changes. -/
theorem exists_label_iff_isFixed {d : EquatorialSphere P E}
    {f : orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)} :
    (∃ x : PointLabel d.isEquator, x.hom = f) ↔ IsFixed d f := by
  rw [exists_label_iff_strand]
  constructor
  · intro h b c i j l m n u t w s a a' h₁ h₂ h₃ h₄ h₅ h₆ h₇
    have key (z : 𝟙_ _ ⟶ (w.mon E).X ⊗ (w.mon E).X) : ∃ p : Module.End k _,
        ⇑p = alongWall (X := d.obj) (regionProduct E d.regions).twist z (d.back b i) m n b c i j a
          a' := by
      refine ⟨⟨⟨_, ?_⟩, ?_⟩, rfl⟩ <;> cases b <;> cases c <;> intros <;> simp [joinEnds]
    obtain ⟨p, hp⟩ := key _
    exact (congrFun hp f).symm.trans (h p (isPieceStrand_iff.2
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h₁, h₂, h₃, h₄, h₅, h₆, h₇, hp⟩))
  · intro h p hp
    obtain ⟨b, c, i, j, l, m, n, u, t, w, s, a, a', h₁, h₂, h₃, h₄, h₅, h₆, h₇, h'⟩ :=
      isPieceStrand_iff.1 hp
    exact (congrFun h' f).trans (h _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇)

/-- On a sphere without walls every morphism between the rows is a label. -/
theorem exists_label_of_forall_ne (d : EquatorialSphere P E)
    (hd : ∀ s w, d.sphere.label s ≠ some ⟨2, w⟩)
    (f : orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)) :
    ∃ x : PointLabel d.isEquator, x.hom = f :=
  (exists_label_iff fun _ _ h => (hd _ _ h.2.choose_spec).elim).2
    fun behind b i _ _ _ _ _ _ _ _ _ h => (hd _ _ (label_end d b i behind h).1).elim

/-- So the labels do not depend on the drawing of such a sphere, for any braided categories. -/
theorem nonempty_linearEquiv_labelSpace {d d' : EquatorialSphere P E}
    (h : StratifiedComplex.Class.mk d.sphere = StratifiedComplex.Class.mk d'.sphere)
    (hd : ∀ s w, d.sphere.label s ≠ some ⟨2, w⟩) :
    Nonempty (labelSpace d ≃ₗ[k] labelSpace d') := by
  have hd' (s w) : d'.sphere.label s ≠ some ⟨2, w⟩ := fun hs => by
    obtain ⟨t, ht⟩ := exists_label_of_equivalent
      (StratifiedComplex.class_mk_eq_mk_iff.1 h.symm) ⟨s, hs⟩
    exact hd t w ht
  have key {d : EquatorialSphere P E} (hd : ∀ s w, d.sphere.label s ≠ some ⟨2, w⟩) :
      labelSpace d = ⊤ :=
    Submodule.eq_top_iff'.2 fun f => mem_labelSpace_iff.2 (exists_label_of_forall_ne d hd f)
  obtain ⟨F⟩ := nonempty_linearEquiv_of_class_eq h hd
  exact ⟨(LinearEquiv.ofTop _ (key hd)).trans (F.trans (LinearEquiv.ofTop _ (key hd')).symm)⟩

/-- **The labels do not depend on the drawing.**  For two drawings of spheres of one class, with any
walls, they form isomorphic spaces. -/
theorem nonempty_linearEquiv_labelSpace_of_isRibbon [∀ i, RightRigidCategory (C i)]
    (hθ : ∀ i, IsRibbon (θ i)) {d d' : EquatorialSphere P E}
    (h : StratifiedComplex.Class.mk d.sphere = StratifiedComplex.Class.mk d'.sphere) :
    Nonempty (labelSpace d ≃ₗ[k] labelSpace d') :=
  nonempty_linearEquiv_labels hθ h (fun _ => mem_labelSpace_iff) fun _ => mem_labelSpace_iff

/-- If there is one mark in each row, the labels are the morphisms that commute with the actions of
the walls between the two marks.  It does not matter in which half of the sphere a wall is drawn. -/
theorem exists_linearEquiv_of_one_mark {d : EquatorialSphere P E} (hd : d.HasArcs)
    (i : ∀ b, Fin (d.marks b).length) (hi : ∀ b j, j = i b) :
    ∃ F : (d.obj false (i false) ⟶ d.obj true (i true)) ≃ₗ[k]
        (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true)),
      ∀ f, F f ∈ labelSpace d ↔ ∀ behind w (u : Bool → ℕ) (s : Bool → ℤˣ)
        (a : ∀ b, (w.mon E).X ⊗ d.obj b (i b) ⟶ d.obj b (i b)),
        (∀ b, (u b, ⟨w, s b, a b⟩) ∈ d.ends b (i b) behind) →
        (∃ l, IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧
          [(d.marks false)[i false], u false] <+: l ∧
          [(d.marks true)[i true], u true] <+: l.reverse) →
        (w.mon E).X ◁ f ≫ a true = a false ≫ f := by
  obtain ⟨F, hF⟩ := exists_linearEquiv_withStrand k (regionProduct E d.regions).twist d.obj i hi
  refine ⟨F, fun f => mem_labelSpace_iff.trans ((exists_label_iff hd).trans ⟨?_, ?_⟩)⟩
  · rintro h behind w u s a he ⟨l, hl, h₁, h₂⟩
    exact (hF f behind (s false) (s true) a).1 (h behind false _ _ true _ _ w _ _ _ _ (he false)
      (he true) ⟨l, isArc_of_isPiece hd hl h₁.isInfix, h₁, h₂⟩)
  · rintro h behind b j u b' j' u' w s s' a a' he he' ⟨l, hl, h₁, h₂⟩
    have hj := hi b j
    have hj' := hi b' j'
    subst hj hj'
    have key := fun (u : Bool → ℕ) (s : Bool → ℤˣ) a he hl =>
      (hF f behind (s false) (s true) a).2 (h behind w u s a he hl)
    rcases b <;> rcases b'
    · exact (ne_of_ends hl.1 h₁ h₂ rfl).elim
    · exact key (fun | false => u | true => u') (fun | false => s | true => s')
        (fun | false => a | true => a') (fun | false => he | true => he')
        ⟨l, (isArc_iff.1 hl).2, h₁, h₂⟩
    · exact (key (fun | false => u' | true => u) (fun | false => s' | true => s)
        (fun | false => a' | true => a) (fun | false => he' | true => he)
        ⟨l.reverse, isPiece_reverse (isArc_iff.1 hl).2, h₂, l.reverse_reverse.symm ▸ h₁⟩).symm
    · exact (ne_of_ends hl.1 h₁ h₂ rfl).elim

/-- In a wall the labels are the endomorphisms of its algebra as a bimodule. -/
theorem exists_wall_label_iff (w : WallLabel P)
    (g : ((ownWall w).mon E).X ⟶ ((ownWall w).mon E).X) :
    let d := wallDrawing E w
    (∃ x : PointLabel d.isEquator, x.hom = g ▷ 𝟙_ _) ↔
      IsBimoduleEnd ((ownWall w).mon E) g :=
  exists_wallPoint_iff E w g

/-- If both crossings of the wall are drawn in the same row, the pairing of the algebra and its
copairing are labels, with those endomorphisms of the algebra that are endomorphisms of
bimodules. -/
theorem exists_cup_label_iff (w : WallLabel P) (h : IsRibbon (regionProduct E (ownRegions w)).twist)
    (b row : Bool) (g : ((ownWall w).mon E).X ⟶ ((ownWall w).mon E).X) :
    let d := cupDrawing E w b row
    (∃ x : PointLabel d.isEquator, x.hom = cupHom E w h b g row) ↔
      IsBimoduleEnd ((ownWall w).mon E) g :=
  exists_cupPoint_iff_bimodule E w h b row g

/-- So no strand changes the pairing or the copairing. -/
theorem isFixed_cup (w : WallLabel P) (h : IsRibbon (regionProduct E (ownRegions w)).twist)
    (b row : Bool) : IsFixed (cupDrawing E w b row) (cupHom E w h b (𝟙 _) row) :=
  exists_label_iff_isFixed.1 ((exists_cup_label_iff w h b row _).2
    (⟨by simp, by simp⟩ : IsBimoduleEnd ((ownWall w).mon E) (𝟙 _)))

attribute [local instance] regionPivotal in
/-- So the labels do not depend on the drawing. -/
theorem nonempty_linearEquiv_cup (w : WallLabel P)
    (h : IsRibbon (regionProduct E (ownRegions w)).twist) (b row : Bool) :
    Nonempty (labelSpace (wallDrawing E w) ≃ₗ[k] labelSpace (cupDrawing E w b row)) := by
  let e : (((ownWall w).mon E).X ⟶ ((ownWall w).mon E).X) ≃ₗ[k]
      (orderedTensor ((wallDrawing E w).obj false) ⟶ orderedTensor ((wallDrawing E w).obj true)) :=
    rowEquiv k _ _
  obtain ⟨G, hG⟩ : ∃ G : (((ownWall w).mon E).X ⟶ ((ownWall w).mon E).X) ≃ₗ[k] _,
      ∀ g, G g = cupHom E w h b g row := by
    have key := exists_linearEquiv_pairing k (A := (ownAlgebra E w h).obj)
    cases row
    exacts [key.1, key.2]
  refine ⟨(e.symm.trans G).ofSubmodules _ _ (Submodule.ext fun f => ?_)⟩
  obtain ⟨g, rfl⟩ := G.surjective f
  have he : (e.symm.trans G).symm (G g) = g ▷ 𝟙_ _ :=
    (congrArg e (G.symm_apply_apply g)).trans (rowEquiv_apply k g)
  rw [Submodule.mem_map_equiv, mem_labelSpace_iff, mem_labelSpace_iff, he, hG]
  exact (exists_wallPoint_iff E w g).trans (exists_cupPoint_iff_bimodule E w h b row g).symm

/-- If there is only one puncture, so that the wall comes back to it, the labels are the central
elements of the algebra. -/
theorem exists_loop_label_iff (w : WallLabel P) (behind : Bool)
    (g : 𝟙_ (regionProduct E (ownRegions w)).carrier ⟶ ((ownWall w).mon E).X) :
    let d := loopDrawing E w true behind
    (∃ x : PointLabel d.isEquator, x.hom = g ≫ (ρ_ _).inv) ↔
      (ρ_ _).inv ≫ _ ◁ g ≫ μ = (λ_ _).inv ≫ g ▷ _ ≫ μ[((ownWall w).mon E).X] :=
  exists_loopPoint_iff w behind g

/-- So there are as many labels as for the other drawings. -/
theorem nonempty_linearEquiv_loop (w : WallLabel P) (behind : Bool) :
    Nonempty (labelSpace (wallDrawing E w) ≃ₗ[k] labelSpace (loopDrawing E w true behind)) := by
  let A := (ownWall w).mon E
  let F : (orderedTensor ((wallDrawing E w).obj false) ⟶
      orderedTensor ((wallDrawing E w).obj true)) →ₗ[k]
        (orderedTensor ((loopDrawing E w true behind).obj false) ⟶
          orderedTensor ((loopDrawing E w true behind).obj true)) :=
    Linear.leftComp k (A.X ⊗ 𝟙_ _) (η[A.X] ≫ (ρ_ A.X).inv)
  have hF (g : A.X ⟶ A.X) : F (g ▷ 𝟙_ _) = (η ≫ g) ≫ (ρ_ A.X).inv := by
    change (η ≫ (ρ_ A.X).inv) ≫ g ▷ 𝟙_ _ = _
    simp
  have hw {h} (hh : h ∈ labelSpace (wallDrawing E w)) :
      ∃ g : A.X ⟶ A.X, IsBimoduleEnd A g ∧ g ▷ 𝟙_ _ = h := by
    obtain ⟨g, rfl⟩ := (rowEquiv k A.X A.X).surjective h
    rw [rowEquiv_apply] at hh ⊢
    exact ⟨g, (exists_wallPoint_iff E w g).1 (mem_labelSpace_iff.1 hh), rfl⟩
  have hm (h) (hh : h ∈ labelSpace (wallDrawing E w)) :
      F h ∈ labelSpace (loopDrawing E w true behind) := by
    obtain ⟨g, hg, rfl⟩ := hw hh
    obtain ⟨h₁, h₂⟩ := eq_of_isBimoduleEnd hg
    exact hF g ▸ mem_labelSpace_iff.2 ((exists_loop_label_iff w behind _).2 (h₁.trans h₂.symm))
  refine ⟨.ofBijective (F.restrict hm) ⟨fun x y hxy => Subtype.ext ?_, fun x => ?_⟩⟩
  · obtain ⟨g, hg, h⟩ := hw x.2
    obtain ⟨g', hg', h'⟩ := hw y.2
    have e : F (g ▷ 𝟙_ _) = F (g' ▷ 𝟙_ _) := by
      rw [h, h']
      exact congrArg Subtype.val hxy
    replace e := (cancel_mono (ρ_ A.X).inv).1 ((hF g).symm.trans (e.trans (hF g')))
    rw [← h, ← h', ← (eq_of_isBimoduleEnd hg).1, e, (eq_of_isBimoduleEnd hg').1]
  · have key (f : 𝟙_ (regionProduct E (ownRegions w)).carrier ⟶ A.X ⊗ 𝟙_ _) :
        ∃ g, g ≫ (ρ_ A.X).inv = f := ⟨f ≫ (ρ_ A.X).hom, by simp⟩
    obtain ⟨f, hf⟩ := key x.1
    have hc := (exists_loop_label_iff w behind f).1 (mem_labelSpace_iff.1 (hf ▸ x.2))
    exact ⟨⟨_, mem_labelSpace_iff.2 ((exists_wallPoint_iff E w _).2 (isBimoduleEnd_of_central hc))⟩,
      Subtype.ext ((hF _).trans ((congrArg (· ≫ _) (one_comp_mul f)).trans hf))⟩

/-- If this puncture is in the lower row, they are the traces on the algebra. -/
theorem exists_loop_trace_iff (w : WallLabel P) (behind : Bool)
    (g : ((ownWall w).mon E).X ⟶ 𝟙_ (regionProduct E (ownRegions w)).carrier) :
    let d := loopDrawing E w false behind
    (∃ x : PointLabel d.isEquator, x.hom = (ρ_ _).hom ≫ g) ↔ μ ≫ g =
      (regionProduct E (ownRegions w)).twist.hom.app _ ▷ _ ≫ (β_ _ _).hom ≫
        μ[((ownWall w).mon E).X] ≫ g :=
  exists_loopTrace_iff w behind g

/-- In particular the unit is a label, which no strand changes. -/
theorem isFixed_loop (w : WallLabel P) (behind : Bool) :
    IsFixed (loopDrawing E w true behind) (η[((ownWall w).mon E).X] ≫ (ρ_ _).inv) :=
  exists_label_iff_isFixed.1 ((exists_loop_label_iff w behind _).2 (by simp))

/-- Where a line turns into another one over the same walls, the labels are the morphisms of
multimodules. -/
theorem exists_drawing_of_multimodules (x : LineLabel P E) (M : Bool → LineModule x) :
    ∃ (d : EquatorialSphere P E) (F : ((M false).obj ⟶ (M true).obj) ≃ₗ[k]
        (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))),
      (∀ b, markLabels d.toSphereDrawing b = [some ⟨1, withModule x (M b)⟩]) ∧
      ∀ f, F f ∈ labelSpace d ↔ ∀ i, ((x.wall i).mon E).X ◁ f ≫ (withModule x (M true)).act i =
        (withModule x (M false)).act i ≫ f := by
  exact ⟨lineDrawing x M, lineEquiv x M, fun b => congrArg (fun z => [z]) (lineSphere_pole x M b).1,
    fun f => mem_labelSpace_iff.trans (exists_linePoint_iff x M f)⟩

/-- Points in one wall can be composed. -/
theorem exists_wall_comp (w : WallLabel P) :
    let d := wallDrawing E w
    ∀ y z : PointLabel d.isEquator,
      ∃ t : PointLabel d.isEquator, t.hom = y.hom ≫ z.hom := by
  intro d y z
  obtain ⟨f, hf⟩ := (rowEquiv k _ _).surjective y.hom
  obtain ⟨g, hg⟩ := (rowEquiv k _ _).surjective z.hom
  rw [rowEquiv_apply] at hf hg
  have h₁ := (exists_wallPoint_iff E w f).1 ⟨y, hf.symm⟩
  obtain ⟨t, ht⟩ := (exists_wallPoint_iff E w (f ≫ g)).2
    (h₁.comp ((exists_wallPoint_iff E w g).1 ⟨z, hg.symm⟩))
  exact ⟨t, by rw [ht, ← hf, ← hg]; exact comp_whiskerRight _ _ _⟩

/-- The identity of its multimodule is the label of a point at which nothing happens to a line. -/
theorem exists_line_id (x : LineLabel P E) (M : LineModule x) :
    let d := lineDrawing x fun _ => M
    ∃ y : PointLabel d.isEquator, y.hom = 𝟙 _ := by
  obtain ⟨y, hy⟩ := (exists_linePoint_iff x (fun _ => M) (𝟙 _)).2 fun i =>
    ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).trans
      (Category.comp_id _).symm
  exact ⟨y, hy.trans ((lineEquiv_apply x _ _).trans
    ((congrArg (· ▷ 𝟙_ _) (CategoryTheory.Functor.map_id _ _)).trans (id_whiskerRight _ _)))⟩

/-- So can two points on a line, where it turns into another one and that into a third one. -/
theorem exists_line_comp (x : LineLabel P E) (M : Fin 3 → LineModule x) :
    let d (i j : Fin 3) := lineDrawing x fun b => M (if b then j else i)
    ∀ (y : PointLabel (d 0 1).isEquator)
      (z : PointLabel (d 1 2).isEquator),
      ∃ t : PointLabel (d 0 2).isEquator,
        t.hom = y.hom ≫ z.hom := by
  intro d y z
  obtain ⟨f, hf⟩ := (lineEquiv x _).surjective y.hom
  obtain ⟨g, hg⟩ := (lineEquiv x _).surjective z.hom
  obtain ⟨t, ht⟩ := (exists_linePoint_iff x (fun b => M (if b then 2 else 0)) (f ≫ g)).2 fun i =>
    action_comp ((exists_linePoint_iff x _ f).1 ⟨y, hf.symm⟩ i)
      ((exists_linePoint_iff x _ g).1 ⟨z, hg.symm⟩ i)
  refine ⟨t, ?_⟩
  rw [ht, ← hf, ← hg, lineEquiv_apply, lineEquiv_apply, lineEquiv_apply, Functor.map_comp]
  exact comp_whiskerRight _ _ _

end General

section Strands

open ComonObj

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

attribute [local instance] regionPivotal

/-- Two strands of the algebra of a wall, one on either side of a morphism, project it to the labels
of points in the wall. -/
theorem exists_projection_wall (w : WallLabel P)
    (h : IsRibbon (regionProduct E (ownRegions w)).twist) :
    let A := (ownAlgebra E w h).obj
    ∃ p : Module.End k (A ⟶ A), (∀ g, p g = Δ ≫ (Δ ≫ A ◁ g ≫ μ) ▷ A ≫ μ) ∧
      LinearMap.IsProj ((labelSpace (wallDrawing E w)).comap (rowEquiv k A A).toLinearMap) p := by
  have hA := isProj_besideStrands k ((isDeltaSeparableSymmetric_iff_pairing h.1 _).1
    (ownAlgebra E w h).isDeltaSeparableSymmetric).1
  have key (g : (ownAlgebra E w h).obj ⟶ (ownAlgebra E w h).obj) :
      rowEquiv k _ _ g ∈ labelSpace (wallDrawing E w) ↔ IsBimoduleEnd ((ownWall w).mon E) g :=
    mem_labelSpace_iff.trans ((iff_of_eq (by rw [rowEquiv_apply]; rfl)).trans
      (exists_wallPoint_iff E w g))
  exact ⟨besideStrands k _, fun _ => rfl, fun g => (key _).2 (hA.1 g),
    fun g hg => hA.2 g ((key g).1 hg)⟩

/-- Strands of the algebras of all walls of a line, joined to a morphism before it and after it,
project it to the labels of points on the line. -/
theorem exists_projection_line (x : LineLabel P E) (M : Bool → LineModule x) :
    ∃ p : Fin x.size → Module.End k ((M false).obj ⟶ (M true).obj),
      (∀ i f, letI A := (x.wall i).algebra E x.isRibbon
        p i f = (λ_ _).inv ≫ (η[A.obj] ≫ Δ ≫ if x.sign i = 1 then 𝟙 _ else (β_ _ _).inv) ▷ _ ≫
          (α_ _ _ _).hom ≫ A.obj ◁ ((withModule x (M false)).act i ≫ f) ≫
            (withModule x (M true)).act i) ∧
      LinearMap.IsProj ((labelSpace (lineDrawing x M)).comap (lineEquiv x M).toLinearMap)
        (List.ofFn p).prod := by
  refine ⟨AdditionalLemmas.RTDefect.lineStrand x M, fun i f => rfl, ?_⟩
  refine (congrArg (LinearMap.IsProj · _) (Submodule.ext fun f => ?_)).mpr
    (AdditionalLemmas.RTDefect.isProj_lineStrand x M)
  exact (mem_labelSpace_iff.trans (exists_linePoint_iff x M f)).trans (Submodule.mem_iInf
    fun i => moduleMaps k ((withModule x (M false)).act i) ((withModule x (M true)).act i)).symm

/-- A point in a wall can be pushed onto a line at which the wall ends.  Its label `g` becomes the
action of `g 1`. -/
theorem exists_pushed_label (x : LineLabel P E) (i : Fin x.size)
    (g : (x.wall i).1.surface.obj ⟶ (x.wall i).1.surface.obj)
    (h : (wallFunctor P E _ _ _).map g ▷ 𝟙_ _ ∈ labelSpace (wallDrawing E (x.wall i).1)) :
    let d := lineDrawing x fun _ => x.multimodule
    ∃ z : PointLabel d.isEquator, z.hom = lineEquiv x _
      ((λ_ _).inv ≫ (η[((x.wall i).mon E).X] ≫ (wallFunctor P E _ _ _).map g) ▷ x.obj ≫
        x.act i) := by
  classical
  have hR : ownRegions (x.wall i).1 ⊆ loopRegions x.region := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact (x.wall i).2
  have hg := isBimoduleEnd_wallFunctor E hR (ownWall (x.wall i).1)
    ((exists_wallPoint_iff E (x.wall i).1 _).1 (mem_labelSpace_iff.1 h))
  refine (exists_linePoint_iff x (fun _ => x.multimodule) (elementAct _ (x.act i))).2 fun j => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · exact elementAct_of_braidCommute _ (.inl (braidCommute_act x h))
  · exact elementAct_of_isBimoduleEnd hg (isSignedAction_act x i)
  · exact elementAct_of_braidCommute _ (.inr (braidCommute_act x h))

end Strands

section Region

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- An algebra `A` of the category of a region labels a wall inside it, and the labels of points in
this wall are the endomorphisms of `A` as a bimodule. -/
theorem exists_drawing_of_algebra (h : ∀ i, IsRibbon (θ i)) (r : ι) (A : C r) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ r) (h r).1; IsDeltaSeparableSymmetric A) :
    ∃ (a : SurfaceLabel (P r r)) (d : EquatorialSphere P E)
      (F : (A ⟶ A) ≃ₗ[k] (orderedTensor (d.obj false) ⟶ orderedTensor (d.obj true))),
      a.obj = (P r r).pairing.obj (A, 𝟙_ (C r)) ∧
      (∀ b, markLabels d.toSphereDrawing b = [some ⟨2, ⟨r, r, a⟩⟩]) ∧
      ∀ g, F g ∈ labelSpace d ↔ A ◁ g ≫ μ = μ ≫ g ∧ g ▷ A ≫ μ = μ ≫ g := by
  classical
  let w : WallLabel P := ⟨r, r, surfaceLeft P (h r) (h r) A hA⟩
  have hr : r ∈ ownRegions w := (ownWall w).2.1
  let F := regionFunctor E (ownRegions w) hr
  have hF := bijective_regionFunctor_map (E := E) (Finset.pair_eq_singleton r) hr A A
  have : F.Faithful := ⟨fun h => (bijective_regionFunctor_map (E := E)
    (Finset.pair_eq_singleton r) hr _ _).1 h⟩
  let φ : (ownWall w).mon E ≅ F.mapMon.obj ⟨A⟩ :=
    pairOneIso F F (P r r) _ (wallFunctorIso P E _ hr hr)
      (isMonoidal_wallFunctorIso P E _ hr hr) ⟨A⟩
  let e := ((Mon.forget _).mapIso φ).symm
  let G := (LinearEquiv.ofBijective (F.mapLinearMap k) hF).trans (Linear.homCongr k e e)
  have hG (g : A ⟶ A) : rowEquiv k _ _ (G g) = (φ.hom.hom ≫ F.map g ≫ φ.inv.hom) ▷ 𝟙_ _ :=
    (rowEquiv_apply k _).trans (congrArg (· ▷ _) (Category.assoc _ _ _))
  refine ⟨w.surface, wallDrawing E w, G.trans (rowEquiv k _ _), rfl, fun b => ?_, fun g => ?_⟩
  · refine congrArg (fun z => [z]) (label_wallSphere_wall E (w := w)
      (u := {if b then 0 else 2}) ?_)
    revert b
    decide +kernel
  · refine Iff.trans ?_ ((exists_wallPoint_iff E w _).trans (isBimoduleEnd_conj_iff F φ g))
    rw [← hG g]
    exact mem_labelSpace_iff

/-- Where lines without walls in the region `r` with the objects `X false` arrive at a point and
lines with the objects `X true` leave it, the labels are the morphisms between the products of these
objects. -/
theorem exists_drawing_of_objects (h : ∀ i, IsRibbon (θ i)) (r : ι) {n : Bool → ℕ}
    (X : ∀ b, Fin (n b) → C r) (hX : ∀ b i, (θ r).hom.app (X b i) = 𝟙 (X b i)) :
    ∃ (x : ∀ b, Fin (n b) → LineLabel P E) (d : EquatorialSphere P E),
      (∀ b i, (x b i).size = 0 ∧ ∃ hr : r ∈ loopRegions (x b i).region,
        Nonempty ((regionFunctor E _ hr).obj (X b i) ≅ (x b i).obj)) ∧
      (∀ b, markLabels d.toSphereDrawing b = List.ofFn fun i => some ⟨1, x b i⟩) ∧
      Nonempty (labelSpace d ≃ₗ[k] (orderedTensor (X false) ⟶ orderedTensor (X true))) := by
  have hE : IsRibbon (regionProduct E (insideRegions r 0)).twist :=
    isRibbon_regionProduct _ fun _ => h _
  let x (b : Bool) (i : Fin (n b)) : LineLabel P E := bulkLine P E r (X b i) hE (hX b i)
  obtain ⟨d, hn, hd, hw, hx⟩ := exists_parallelDrawing P E r (x := x) fun b i => ⟨rfl, fun _ => rfl⟩
  have hr : r ∈ d.regions := hd ▸ mem_insideRegions r 0
  obtain ⟨F⟩ := nonempty_linearEquiv_rows hr (hd.trans (insideRegions_eq r 0)) hn X fun b i => by
    obtain ⟨hR, h⟩ := exists_strand_line d.toSphereDrawing b i (hx b i).1
    exact ⟨((regionInclusionIso E hR r (mem_insideRegions r 0)).app _).symm ≪≫
      eqToIso (congrArg StrandLabel.obj h).symm⟩
  refine ⟨x, d, fun b i => ⟨rfl, mem_insideRegions r 0, ⟨Iso.refl _⟩⟩,
    fun b => List.ext_getElem ?_ fun i h _ => ?_, ⟨(LinearEquiv.ofTop _
      (Submodule.eq_top_iff'.2 fun f => ?_)).trans F.symm⟩⟩
  · exact (List.length_map _).trans ((hn b).trans List.length_ofFn.symm)
  · rw [List.getElem_ofFn]
    exact (List.getElem_map _).trans (hx b ⟨i, h.trans_eq (List.length_map _)⟩).1
  · exact mem_labelSpace_iff.2 (exists_label_of_forall_ne d hw f)

end Region

section Graded

open DefectTQFT.RTDefect.GradedAlgebra

/-- Not every morphism is a label: the twist of the group algebra of a wall is none. -/
theorem not_exists_twist_label :
    let d := gradedDrawing
    ¬ ∃ x : PointLabel d.isEquator,
      x.hom = wallTwist gradedRegions gradedWall ▷ 𝟙_ _ :=
  fun h => wallTwist_gradedWall_ne (wallTwist_eq_id _ _ ((exists_wallPoint_iff _ _ _).1 h).1)

/-- So the cylinder around a point in this wall is not the identity. -/
theorem prod_strands_ne_one {ps : List (Module.End _ (orderedTensor (gradedDrawing.obj false) ⟶
    orderedTensor (gradedDrawing.obj true)))} (h : ∀ p, p ∈ ps ↔ IsPieceStrand gradedDrawing p) :
    ps.prod ≠ 1 := fun h₁ =>
  have h₂ := (isProj_prod_strands gradedDrawing).2 ps h
  not_exists_twist_label (mem_labelSpace_iff.1 ((h₁ ▸ h₂).map_mem _))

end Graded

end DefectTQFT.RTDefect

end
