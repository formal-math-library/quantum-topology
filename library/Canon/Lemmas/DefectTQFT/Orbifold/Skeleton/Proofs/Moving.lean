/-
Points on the discs dual to a triangulation may act on any of the lines around the disc.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Proofs.Points

/-!
# Moving points on discs

The point of a disc, labelled by a central endomorphism of `A`, acts on a line around the disc
beside the coupon of a tetrahedron there.  Since the coupons are linear and endomorphisms slide
along the lines, it may act on any line around the disc, at any tetrahedron, without a change of the
map.

## Main definitions

* `DefectTQFT.discAct`: the action of a point of a disc on a line.
* `DefectTQFT.PointMaps.act`: the morphisms at the tetrahedra with endomorphisms of the lines.
* `DefectTQFT.pointAt`: the point of a disc acts on one line at one tetrahedron.

## Main results

* `DefectTQFT.isGraphMap_points_iff_of_natural`: endomorphisms slide along a line.
* `DefectTQFT.isGraphMap_pointAt_iff`: the point of a disc may act on any line around it.
-/

open CategoryTheory MonoidalCategory DGGPR FieldTheoryResults.Orbifold
open FurtherTheorems.GeneralisedOrbifolds
open scoped Manifold

noncomputable section

universe v u

namespace DefectTQFT

section Discs

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] {A : C} [MonObj A]

open Classical in
/-- The endomorphism `γ` of `A` acts on the line dual to the triangle `F` for the disc dual to `e`,
if `e` is an edge of `F`. -/
def discAct (L : t.toTriangulation.Simplex 2 → ActedLine A) (e : t.toTriangulation.Simplex 1)
    (γ : A ⟶ A) (F : t.toTriangulation.Simplex 2) : (L F).X ⟶ (L F).X :=
  let φ i := if F.face i = e then (L F).act i γ else 𝟙 _
  φ 0 ≫ φ 1 ≫ φ 2

variable {L : t.toTriangulation.Simplex 2 → ActedLine A} {γ : A ⟶ A}

/-- The action on the lines at a tetrahedron. -/
theorem discAct_face {s : t.toTriangulation.Simplex 3} {i j : Fin 4} (h : i < j) (l : Fin 4) :
    discAct L (s.edge i j h) γ (s.face l) =
      if l = faceBefore i j then (L (s.face l)).act (indexIn l (faceBefore j i)) γ
      else if l = faceBefore j i then (L (s.face l)).act (indexIn l (faceBefore i j)) γ
      else 𝟙 _ := by
  have key : ∀ i j l : Fin 4, i < j → ∀ k : Fin 3,
      (l.succAbove (k.succAbove 0) = i ∧ l.succAbove (k.succAbove 1) = j) ↔
        (l = faceBefore i j ∧ k = indexIn l (faceBefore j i)) ∨
          (l ≠ faceBefore i j ∧ l = faceBefore j i ∧ k = indexIn l (faceBefore i j)) := by
    decide
  simp only [discAct, face_face_eq_iff, key i j l h]
  have hact (k₀ : Fin 3) (φ : Fin 3 → ((L (s.face l)).X ⟶ (L (s.face l)).X)) :
      ((if (0 : Fin 3) = k₀ then φ 0 else 𝟙 _) ≫ (if (1 : Fin 3) = k₀ then φ 1 else 𝟙 _) ≫
        if (2 : Fin 3) = k₀ then φ 2 else 𝟙 _) = φ k₀ := by
    fin_cases k₀ <;> simp
  by_cases h₁ : l = faceBefore i j
  · rw [if_pos h₁, ← hact (indexIn l (faceBefore j i)) fun i => (L (s.face l)).act i γ]
    simp only [h₁, true_and, ne_eq, not_true_eq_false, false_and, or_false]
  rw [if_neg h₁]
  by_cases h₂ : l = faceBefore j i
  · rw [if_pos h₂, ← hact (indexIn l (faceBefore i j)) fun i => (L (s.face l)).act i γ]
    simp only [eq_false h₁, eq_true h₂, ne_eq, not_false_eq_true, true_and, false_and, false_or]
  · simp [h₁, h₂]

/-- Equal morphisms of the lines on one side. -/
theorem lineMap_congr {N N' : Fin 4 → C} {φ ψ : ∀ i, N i ⟶ N' i} {side : Bool}
    (h : ∀ i, DualModel.isUpper i = side → φ i = ψ i) : lineMap φ side = lineMap ψ side := by
  cases side
  · exact congrArg₂ _ (h 2 rfl) (h 0 rfl)
  · exact congrArg₂ _ (h 1 rfl) (h 3 rfl)

theorem lineMap_id {N : Fin 4 → C} (side : Bool) : lineMap (fun i => 𝟙 (N i)) side = 𝟙 _ := by
  cases side
  exacts [id_tensorHom_id _ _, id_tensorHom_id _ _]

/-- Morphisms at the points dual to the tetrahedra, composed with endomorphisms of the lines. -/
def PointMaps.act {M : t.toTriangulation.Simplex 2 → C} (f : PointMaps t M)
    (φ : t.toTriangulation.Simplex 3 → ∀ F, M F ⟶ M F) : PointMaps t M := fun s =>
  lineMap (fun i => φ s (s.face i)) _ ≫ f s ≫ lineMap (fun i => φ s (s.face i)) _

open Classical in
/-- The point `γ` of the disc dual to `e` acts on the line `F₀` at the tetrahedron `s₀`. -/
def pointAt (L : t.toTriangulation.Simplex 2 → ActedLine A) (e : t.toTriangulation.Simplex 1)
    (γ : A ⟶ A) (s₀ : t.toTriangulation.Simplex 3) (F₀ : t.toTriangulation.Simplex 2)
    (s : t.toTriangulation.Simplex 3) (F : t.toTriangulation.Simplex 2) : (L F).X ⟶ (L F).X :=
  if s = s₀ ∧ F = F₀ then discAct L e γ F else 𝟙 _

end Discs

section Labels

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'} {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] {A : C} [FrobeniusObj A]
  {L : t.toTriangulation.Simplex 2 → ActedLine A} {γ : A ⟶ A}

omit [BraidedCategory C] in
/-- The point of a disc acts at a tetrahedron on the line where the way round the disc enters. -/
theorem pointAt_face {s : t.toTriangulation.Simplex 3} {i j : Fin 4} (h : i < j) (b : Bool) :
    (fun l => pointAt L (s.edge i j h) γ s (s.face (entry b i j)) s (s.face l)) =
      faceAct (fun l => L (s.face l)) (entry b i j) (entry b j i) γ := by
  have hne : ∀ i j : Fin 4, i < j → faceBefore j i ≠ faceBefore i j := by decide
  funext l
  simp only [pointAt, true_and, s.face_injective.eq_iff, discAct_face, faceAct]
  cases b <;> simp only [entry, cond_true, cond_false] <;> split_ifs with h <;> simp_all

/-- A point on a disc acts on the lines of the disc at one tetrahedron alike. -/
theorem act_pointAt_eq (hγ : IsCentralEnd γ) {f : PointMaps t fun F => (L F).X}
    (hf : ∀ s, IsPointLabel (fun i => L (s.face i)) (f s)) {e : t.toTriangulation.Simplex 1}
    {s : t.toTriangulation.Simplex 3} {F F' : t.toTriangulation.Simplex 2} (he : e.1 ⊆ F.1)
    (hF : F.1 ⊆ s.1) (he' : e.1 ⊆ F'.1) (hF' : F'.1 ⊆ s.1) :
    f.act (pointAt L e γ s F) = f.act (pointAt L e γ s F') := by
  obtain ⟨i, j, h, rfl⟩ := exists_edge_eq (he.trans hF)
  obtain ⟨l, rfl⟩ := TriangulationB.Simplex.exists_face_eq hF
  obtain ⟨l', rfl⟩ := TriangulationB.Simplex.exists_face_eq hF'
  rw [edge_subset_face_iff] at he he'
  have key : ∀ i j l : Fin 4, i < j → l ≠ i ∧ l ≠ j → l = faceBefore i j ∨ l = faceBefore j i := by
    decide
  have hmain : f.act (pointAt L (s.edge i j h) γ s (s.face (faceBefore i j))) =
      f.act (pointAt L (s.edge i j h) γ s (s.face (faceBefore j i))) := by
    funext u
    by_cases hu : u = s
    · subst hu
      have h₁ := pointAt_face (L := L) (γ := γ) (s := u) h true
      have h₂ := pointAt_face (L := L) (γ := γ) (s := u) h false
      simp only [entry, cond_true, cond_false] at h₁ h₂
      rw [PointMaps.act, PointMaps.act, h₁, h₂]
      exact (hf u).act_eq hγ h
    · simp only [PointMaps.act, pointAt, hu, false_and, if_false]
  rcases key i j l h he with rfl | rfl <;> rcases key i j l' h he' with rfl | rfl
  exacts [rfl, hmain, hmain.symm, rfl]

end Labels

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {r : k}
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'} {M : t.toTriangulation.Simplex 2 → C}

/-- **Endomorphisms slide along a line** from one tetrahedron to the other. -/
theorem isGraphMap_points_iff_of_natural (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    {F₀ : t.toTriangulation.Simplex 2} (hF₀ : F₀.1 ∉ t.endFaces) {φ : ∀ F, M F ⟶ M F}
    (hφ : ∀ F, F ≠ F₀ → φ F = 𝟙 _) {f f' : PointMaps t M}
    (h : ∀ s, lineMap (fun i => φ (s.face i)) _ ≫ f s = f' s ≫ lineMap (fun i => φ (s.face i)) _)
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} :
    (facesData t M f.coupons).IsGraphMap Z.map n m ↔
      (facesData t M f'.coupons).IsGraphMap Z.map n m := by
  obtain ⟨σ, hσ⟩ := t.exists_tetrahedron F₀.2.1
  obtain ⟨i, hi⟩ := TriangulationB.Simplex.exists_face_eq (s := σ) (t := F₀) hσ
  obtain ⟨x, rfl⟩ : ∃ x : Fin (orbifoldSystem t).card × Fin 4,
      (orbifoldTet t x.1).face x.2.rev = F₀ :=
    ⟨((orbifoldTet t).symm σ, i.rev), by rw [Equiv.apply_symm_apply, Fin.rev_rev, hi]⟩
  obtain ⟨y, hm⟩ := Option.ne_none_iff_exists'.1 fun h =>
    hF₀ ((mate_orbifoldSystem_eq_none_iff t x).1 h)
  have hxy := (mate_orbifoldSystem t x y).1 hm
  refine IsSlide.isGraphMap_iff (φ := fun x => φ ((orbifoldTet t x.1).face x.2.rev))
    (isSlide_of_face hm (fun e => hxy.1 (congrArg _ e.symm))
      (congrArg (fun F => Arrow.mk (φ F)) hxy.2.symm) (fun z hz hz' => ?_) fun a => ?_) hθ hr Z
  · refine congrArg Arrow.mk (hφ _ fun e => ?_)
    by_cases h : z.1 = x.1
    · obtain ⟨a, i⟩ := z
      obtain ⟨b, j⟩ := x
      obtain rfl : a = b := h
      exact hz (congrArg (Prod.mk a) (Fin.rev_injective ((orbifoldTet t a).face_injective e)))
    · have := (mate_orbifoldSystem t x z).2 ⟨fun e' => h ((orbifoldTet t).injective e'), e⟩
      exact hz' (Option.some_injective _ (this.symm.trans hm))
  · have h₁ := tensorHom_comp_eqToHom (rev_port_false t a) fun i => φ ((orbifoldTet t a).face i)
    have h₂ := eqToHom_comp_tensorHom (rev_port_true t a) fun i => φ ((orbifoldTet t a).face i)
    refine ((reassoc_of% h₁) _).trans ((whisker_eq _ ?_).trans (Category.assoc _ _ _).symm)
    exact ((reassoc_of% (h (orbifoldTet t a))) _).trans
      ((whisker_eq _ h₂.symm).trans (Category.assoc _ _ _).symm)

variable {A : C} [FrobeniusObj A] {L : t.toTriangulation.Simplex 2 → ActedLine A} {γ : A ⟶ A}

/-- A point on a disc acts on a line at both tetrahedra alike. -/
theorem isGraphMap_pointAt_iff_of_face (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r)
    (f : PointMaps t fun F => (L F).X) {e : t.toTriangulation.Simplex 1}
    {x y : Fin (orbifoldSystem t).card × Fin 4}
    (h : (orbifoldSystem t).mate x = some y) (hx : (orbifoldSystem t).outgoing x = true)
    {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} :
    (facesData t _ (f.act (pointAt L e γ (orbifoldTet t x.1)
        ((orbifoldTet t x.1).face x.2.rev))).coupons).IsGraphMap Z.map n m ↔
      (facesData t _ (f.act (pointAt L e γ (orbifoldTet t y.1)
        ((orbifoldTet t x.1).face x.2.rev))).coupons).IsGraphMap Z.map n m := by
  classical
  set F₀ := (orbifoldTet t x.1).face x.2.rev
  have hF₀ : F₀.1 ∉ t.endFaces := fun h' => by
    simp [(mate_orbifoldSystem_eq_none_iff t x).2 h'] at h
  refine isGraphMap_points_iff_of_natural hθ hr Z hF₀
    (φ := fun F => if F = F₀ then discAct L e γ F else 𝟙 _) (fun F hF => if_neg hF) fun s => ?_
  have hxy := (mate_orbifoldSystem t x y).1 h
  have hy : (orbifoldSystem t).outgoing y = false := by
    simpa [hx] using TetraSystem.outgoing_mate _ h
  -- the line leaves a tetrahedron by an upper face and enters one by a lower face
  have hout (z : Fin (orbifoldSystem t).card × Fin 4) : (orbifoldSystem t).outgoing z =
      (decide (t.sign (orbifoldTet t z.1) = 1) == DualModel.isUpper z.2.rev) := by
    have hrev : ∀ l : Fin 4, DualModel.isUpper l.rev = !DualModel.isUpper l := by decide
    rw [TetraSystem.outgoing, orbifoldSystem_positive, hrev]
    rcases Int.units_eq_one_or (t.sign (orbifoldTet t z.1)) with h | h <;> rw [h] <;>
      cases DualModel.isUpper z.2 <;> decide
  have hid (z : Fin (orbifoldSystem t).card × Fin 4) (hz : (orbifoldTet t z.1).face z.2.rev = F₀)
      (side : Bool) (hside : DualModel.isUpper z.2.rev ≠ side) :
      lineMap (fun i => if (orbifoldTet t z.1).face i = F₀ then
        discAct L e γ ((orbifoldTet t z.1).face i) else 𝟙 _) side = 𝟙 _ := by
    refine (lineMap_congr fun i hi => if_neg fun he => hside ?_).trans (lineMap_id _)
    rw [← hi, (orbifoldTet t z.1).face_injective (he.trans hz.symm)]
  have hact (u : t.toTriangulation.Simplex 3) (hu : s ≠ u) :
      f.act (pointAt L e γ u F₀) s = f s := by
    simp only [PointMaps.act, pointAt, hu, false_and, if_false, lineMap_id]
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hact' : f.act (pointAt L e γ s F₀) s = lineMap (fun i => if s.face i = F₀ then
      discAct L e γ (s.face i) else 𝟙 _) _ ≫ f s ≫ lineMap (fun i => if s.face i = F₀ then
        discAct L e γ (s.face i) else 𝟙 _) _ := by
    simp only [PointMaps.act, pointAt, true_and]
  by_cases hsx : s = orbifoldTet t x.1
  · subst hsx
    have h₁ := hid x rfl (!decide (t.sign (orbifoldTet t x.1) = 1)) (by
      have := hout x
      rw [hx] at this
      revert this
      cases DualModel.isUpper x.2.rev <;> cases decide (t.sign (orbifoldTet t x.1) = 1) <;> decide)
    rw [hact', h₁, hact _ hxy.1.symm]
    exact (Category.id_comp _).trans (Category.id_comp _)
  rw [hact _ hsx]
  by_cases hsy : s = orbifoldTet t y.1
  · subst hsy
    have h₁ := hid y hxy.2 (decide (t.sign (orbifoldTet t y.1) = 1)) (by
      have := hout y
      rw [hy] at this
      revert this
      cases DualModel.isUpper y.2.rev <;> cases decide (t.sign (orbifoldTet t y.1) = 1) <;> decide)
    rw [hact', h₁]
    exact ((Category.comp_id _).trans (whisker_eq _ (Category.comp_id _))).symm
  · have hne (i) : s.face i ≠ F₀ := fun he => hsy (by
      have := (mate_orbifoldSystem t x ((orbifoldTet t).symm s, i.rev)).2 (by
        rw [Equiv.apply_symm_apply, Fin.rev_rev]
        exact ⟨hsx, he⟩)
      rw [← Option.some_injective _ (this.symm.trans h), Equiv.apply_symm_apply])
    rw [hact _ hsy]
    simp only [hne, if_false, lineMap_id]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- **The point of a disc may act on any line around the disc**, at any tetrahedron there. -/
theorem isGraphMap_pointAt_iff (hθ : TensorCat.IsModular k θ)
    (hr : r ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ r) (hγ : IsCentralEnd γ)
    {f : PointMaps t fun F => (L F).X} (hf : ∀ s, IsPointLabel (fun i => L (s.face i)) (f s))
    {e : t.toTriangulation.Simplex 1} {s s' : t.toTriangulation.Simplex 3}
    {F F' : t.toTriangulation.Simplex 2} (he : e.1 ⊆ F.1) (hF : F.1 ⊆ s.1) (he' : e.1 ⊆ F'.1)
    (hF' : F'.1 ⊆ s'.1) {n : ℤ} {m : Z.obj S ⟶ Z.obj S'} :
    (facesData t _ (f.act (pointAt L e γ s F)).coupons).IsGraphMap Z.map n m ↔
      (facesData t _ (f.act (pointAt L e γ s' F')).coupons).IsGraphMap Z.map n m := by
  have h := t.toTriangulation.reflTransGen_partner_edge e.2.1 e.2.2 (he.trans hF) (he'.trans hF')
  suffices ∀ u, Relation.ReflTransGen _ s u → ∀ G : t.toTriangulation.Simplex 2, e.1 ⊆ G.1 →
      G.1 ⊆ u.1 → ((facesData t _ (f.act (pointAt L e γ s F)).coupons).IsGraphMap Z.map n m ↔
        (facesData t _ (f.act (pointAt L e γ u G)).coupons).IsGraphMap Z.map n m) from
    this _ h F' he' hF'
  intro u hu
  induction hu with
  | refl =>
    intro G heG hG
    rw [act_pointAt_eq hγ hf he hF heG hG]
  | @tail u u' _ hstep ih =>
    intro G heG hG
    obtain ⟨i, i', hp, hei⟩ := hstep
    obtain ⟨hne, hface⟩ := (TetraSystem.partner_eq_some_iff _ _ _).1 hp
    have hu := (orbifoldTet t).apply_symm_apply u
    have hu' := (orbifoldTet t).apply_symm_apply u'
    have hm : (orbifoldSystem t).mate ((orbifoldTet t).symm u, i.rev) =
        some ((orbifoldTet t).symm u', i'.rev) := by
      refine (mate_orbifoldSystem t _ _).2 ?_
      rw [hu, hu', Fin.rev_rev, Fin.rev_rev]
      exact ⟨hne, hface⟩
    have hsub : (u.face i).1 ⊆ u'.1 := hface ▸ Finset.erase_subset _ _
    rw [ih _ hei (Finset.erase_subset _ _), ← act_pointAt_eq hγ hf hei hsub heG hG]
    cases hx : (orbifoldSystem t).outgoing ((orbifoldTet t).symm u, i.rev)
    · have := isGraphMap_pointAt_iff_of_face hθ hr Z f (e := e) (γ := γ) (n := n) (m := m)
        ((orbifoldSystem t).mate_symm _ _ hm) (by
          simpa [hx] using TetraSystem.outgoing_mate _ ((orbifoldSystem t).mate_symm _ _ hm))
      rw [hu, hu', Fin.rev_rev, hface] at this
      exact this.symm
    · have := isGraphMap_pointAt_iff_of_face hθ hr Z f (e := e) (γ := γ) (n := n) (m := m) hm hx
      rwa [hu, hu', Fin.rev_rev] at this

end Map

end DefectTQFT

end
