/-
One frame for the triangles of a region at one of its corners.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SpineGraphs
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.EdgeSides
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.TriangleDegree
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame

/-!
# The frame of a corner of a region

Crossing edges in just two triangles a sheet stays one sheet of the chart of a vertex, so the
triangles on one arc of the link of a vertex lie in the sheet of one frame, in which all listings
that the orientation of the regions counts positively turn positively.

## Main definitions

* `Canon.ShadowRow.IsSectorFrame`: such a frame.

## Main results

* `Canon.ShadowRow.IsSetting.exists_sectorFrame`: it exists.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines Topology
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*}

/-- The turn follows the sign of a reordering. -/
theorem sheetTurn_comp_perm (P : Fin 3 → ℂ) (π : Equiv.Perm (Fin 3)) :
    sheetTurn (P (π 0)) (P (π 1)) (P (π 2)) =
      ((Equiv.Perm.sign π : ℤ) : ℝ) * sheetTurn (P 0) (P 1) (P 2) := by
  induction π using Equiv.Perm.swap_induction_on generalizing P with
  | one => simp
  | swap_mul f x y hxy ih =>
    rw [map_mul, Equiv.Perm.sign_swap hxy]
    simp only [Equiv.Perm.mul_apply]
    rw [ih (fun i => P (Equiv.swap x y i))]
    have key : ∀ x y : Fin 3, x ≠ y →
        sheetTurn (P (Equiv.swap x y 0)) (P (Equiv.swap x y 1)) (P (Equiv.swap x y 2)) =
          -sheetTurn (P 0) (P 1) (P 2) := fun x y hxy => by
      fin_cases x <;> fin_cases y <;>
        first
          | exact absurd rfl hxy
          | (simp [sheetTurn, Complex.mul_im, Equiv.swap_apply_of_ne_of_ne]; ring)
    rw [key x y hxy]
    push_cast
    ring

/-- A triangle's listings are reorderings of each other. -/
theorem exists_perm_of_image_eq [DecidableEq E] {p q : Fin 3 → E} (hp : Function.Injective p)
    (h : Finset.univ.image p = Finset.univ.image q) :
    ∃ π : Equiv.Perm (Fin 3), p = q ∘ π := by
  have hex : ∀ i, ∃ j, q j = p i := fun i => by
    simpa using (h ▸ Finset.mem_image_of_mem p (Finset.mem_univ i) : p i ∈ Finset.univ.image q)
  choose j hj using hex
  have hinj : Function.Injective j := fun a b e => hp (by rw [← hj a, ← hj b, e])
  exact ⟨Equiv.ofBijective j (Finite.injective_iff_bijective.1 hinj), funext fun i => (hj i).symm⟩

/-- The listing of a triangle by three points. -/
theorem image_univ_triple [DecidableEq E] (a b c : E) :
    Finset.univ.image ![a, b, c] = ({a, b, c} : Finset E) := by
  ext u
  simp [Fin.exists_fin_succ, eq_comm]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v : E} {t : Finset E}

/-- The frame of the corner of `t` at `v`: every triangle on the arc is in its sheet and the
positive listings turn positively in it. -/
def IsSectorFrame (hS : IsSpineComplex (restrict K X)) (ε : (restrict K X).RegionOrientation)
    (G : (Fin 4 → ℝ) → E) (κ : Fin 3) (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) (v : E) (t : Finset E) :
    Prop :=
  ∀ t' ∈ (restrict K X).faces, t'.card = 3 → v ∈ t' →
    ArcLinked (linkEdges hS.finite v) (t.erase v) (t'.erase v) →
      ∀ p : Fin 3 → E, (restrict K X).IsOrderedFace p → Finset.univ.image p = t' →
        ε.toFun p = 1 → IsCornerFrame X G κ A p

/-- An edge in just two triangles is not singular. -/
theorem not_isSingularEdge_of_card {L : SimplicialComplex ℝ E} (hL : L.faces.Finite) {z : E}
    (h2 : (trianglesAt hL {v, z}).card = 2) : ¬L.IsSingularEdge v z := by
  rintro ⟨-, h3⟩
  have e : {t | t ∈ L.faces ∧ t.card = 3 ∧ v ∈ t ∧ z ∈ t} =
      (trianglesAt hL {v, z} : Set (Finset E)) := by
    ext t
    simp only [Finset.mem_coe, mem_trianglesAt, mem_ofPred_eq, Finset.insert_subset_iff,
      Finset.singleton_subset_iff, and_assoc]
  rw [e, Set.encard_coe_eq_coe_finsetCard, h2] at h3
  exact absurd h3 (by norm_num)

/-- **The frame of a corner of a region.** -/
theorem IsSetting.exists_sectorFrame [FiniteDimensional ℝ E] (h : IsSetting oW X T K g)
    (hS : IsSpineComplex (restrict K X)) (ε : (restrict K X).RegionOrientation)
    (ht : t ∈ (restrict K X).faces) (ht3 : t.card = 3) (hv : v ∈ t) :
    ∃ κ A, IsSectorFrame hS ε (g v) κ A v t ∧ IsSheetFrame X (g v) κ A := by
  obtain ⟨a, b, hab, hte⟩ := Finset.card_eq_two.1
    (by rw [Finset.card_erase_of_mem hv, ht3] : (t.erase v).card = 2)
  have hva : v ≠ a := fun e => (Finset.mem_erase.1 (hte ▸ Finset.mem_insert_self a _)).1 e.symm
  have hvb : v ≠ b := fun e =>
    (Finset.mem_erase.1 (hte ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1 e.symm
  obtain ⟨p₀, hp₀, hp₀t, hp₀ε⟩ : ∃ p, (restrict K X).IsOrderedFace p ∧
      Finset.univ.image p = t ∧ ε.toFun p = 1 := by
    have hinj : Function.Injective ![v, a, b] := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [hva, hvb, hab, hva.symm, hvb.symm, hab.symm]
    have him : Finset.univ.image ![v, a, b] = t := by
      rw [image_univ_triple, ← hte, Finset.insert_erase hv]
    have hord : (restrict K X).IsOrderedFace ![v, a, b] := ⟨hinj, him.symm ▸ ht⟩
    rcases ε.toFun_eq_one_or _ hord with e | e
    · exact ⟨_, hord, him, e⟩
    · refine ⟨![v, a, b] ∘ Equiv.swap 1 2, ⟨hinj.comp (Equiv.injective _), ?_⟩, ?_, ?_⟩
      · rw [← Finset.image_image, Finset.image_univ_equiv]
        exact hord.2
      · rw [← Finset.image_image, Finset.image_univ_equiv, him]
      · rw [ε.toFun_comp_perm, e, Equiv.Perm.sign_swap (by decide)]
        rfl
  obtain ⟨i, hi⟩ : ∃ i, p₀ i = v := by simpa using (hp₀t.symm ▸ hv : v ∈ Finset.univ.image p₀)
  subst hi
  obtain ⟨κ, A, hA⟩ := h.exists_cornerFrame hp₀ i
  refine ⟨κ, A, ?_, hA.frame⟩
  set v := p₀ i
  -- the frame passes from triangle to triangle
  let P : E → ℂ := fun z => LineField.planeCoord (cornerCoord A (g v) z)
  let Good : Finset E → Prop := fun t' =>
    (∀ x ∈ convexHull ℝ (t' : Set E), InSheet κ (cornerCoord A (g v) x)) ∧
      ∀ p : Fin 3 → E, (restrict K X).IsOrderedFace p → Finset.univ.image p = t' →
        0 < (ε.toFun p : ℝ) * sheetTurn (P (p 0)) (P (p 1)) (P (p 2))
  have hgood0 : Good t := by
    refine ⟨fun x hx => hA.inSheet x (by rw [← hp₀t] at hx; simpa using hx), fun p hp hpt => ?_⟩
    obtain ⟨π, rfl⟩ := exists_perm_of_image_eq hp.1 (hpt.trans hp₀t.symm)
    rw [ε.toFun_comp_perm, hp₀ε, mul_one]
    simp only [Function.comp_apply]
    rw [sheetTurn_comp_perm (fun j => P (p₀ j)) π, ← mul_assoc, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self]
    simpa using hA.turn_pos
  have hclosed : ∀ e', ArcLinked (linkEdges hS.finite v) (t.erase v) e' → Good (insert v e') := by
    intro e' he'
    induction he' with
    | refl => rwa [Finset.insert_erase hv]
    | @tail e₁ e₂ _ hstep ih =>
      obtain ⟨h₁, h₂, z, hz₁, hz₂, hd⟩ := hstep
      obtain ⟨hve₁, hc₁, hf₁⟩ := (mem_linkEdges _).1 h₁
      obtain ⟨hve₂, hc₂, hf₂⟩ := (mem_linkEdges _).1 h₂
      have hvz : v ≠ z := fun e => hve₁ (e ▸ hz₁)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1
        (by rw [Finset.card_erase_of_mem hz₁, hc₁] : (e₁.erase z).card = 1)
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1
        (by rw [Finset.card_erase_of_mem hz₂, hc₂] : (e₂.erase z).card = 1)
      have he₁ : e₁ = {z, x} := by rw [← Finset.insert_erase hz₁, hx]
      have he₂ : e₂ = {z, y} := by rw [← Finset.insert_erase hz₂, hy]
      subst he₁ he₂
      have h3 : ∀ {w : E}, v ∉ ({z, w} : Finset E) → ({z, w} : Finset E).card = 2 →
          ({v, z, w} : Finset E).card = 3 ∧ Function.Injective ![v, z, w] := fun {w} hn hc => by
        refine ⟨by rw [Finset.card_insert_of_notMem hn, hc], ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        have hzw : z ≠ w := fun e => by subst e; simp at hc
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [hn.1, hn.2, hzw, Ne.symm hn.1, Ne.symm hn.2, hzw.symm]
      obtain ⟨hxc, hxi⟩ := h3 hve₁ hc₁
      obtain ⟨hyc, hyi⟩ := h3 hve₂ hc₂
      have hox : (restrict K X).IsOrderedFace ![v, z, x] :=
        ⟨hxi, by rw [image_univ_triple]; exact hf₁⟩
      have hoy : (restrict K X).IsOrderedFace ![v, z, y] :=
        ⟨hyi, by rw [image_univ_triple]; exact hf₂⟩
      have hturn := ih.2 _ hox (image_univ_triple _ _ _)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hturn
      rw [card_filter_linkEdges hS.finite hvz.symm] at hd
      rcases eq_or_ne y x with rfl | hyx
      · exact ih
      rcases h.exists_edgeSides hA.frame hf₁ hxc ih.1
          (fun e => hturn.ne' (by rw [e, mul_zero])) with
        ⟨y', hy', hy'c, hy'x, hsheet, hneg, honly⟩ | ⟨side, hside, honly⟩
      · obtain rfl : y = y' := (honly y hf₂ hyc).resolve_left hyx
        refine ⟨hsheet, fun p hp hpt => ?_⟩
        obtain ⟨π, rfl⟩ := exists_perm_of_image_eq (q := ![v, z, y]) hp.1
          (by rw [hpt, image_univ_triple])
        rw [ε.toFun_comp_perm]
        simp only [Function.comp_apply]
        rw [sheetTurn_comp_perm (fun j => P (![v, z, y] j)) π]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        let rot : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 2 1
        have hrot : ∀ w, ![w, v, z] = ![v, z, w] ∘ rot ∧ ε.toFun ![w, v, z] = ε.toFun ![v, z, w] :=
          fun w => by
            have e : ![w, v, z] = ![v, z, w] ∘ rot := by
              ext j; fin_cases j <;> simp [rot, Equiv.swap_apply_of_ne_of_ne]
            refine ⟨e, ?_⟩
            rw [e, ε.toFun_comp_perm, map_mul, Equiv.Perm.sign_swap (by decide),
              Equiv.Perm.sign_swap (by decide)]
            simp
        have hord : ∀ {w}, (restrict K X).IsOrderedFace ![v, z, w] →
            (restrict K X).IsOrderedFace ![w, v, z] := fun {w} hw => by
          rw [(hrot w).1]
          refine ⟨hw.1.comp rot.injective, ?_⟩
          rw [← Finset.image_image, Finset.image_univ_equiv]
          exact hw.2
        have hopp : ε.toFun ![v, z, y] = -ε.toFun ![v, z, x] := by
          have := ε.opposite y x v z hyx (not_isSingularEdge_of_card hS.finite hd) (hord hoy)
            (hord hox)
          rwa [(hrot y).2, (hrot x).2] at this
        have hss : (((Equiv.Perm.sign π : ℤˣ) : ℤ) : ℝ) * ((Equiv.Perm.sign π : ℤˣ) : ℤ) = 1 := by
          rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
          simp
        rw [hopp]
        push_cast
        have hx0 : sheetTurn (P v) (P z) (P x) ≠ 0 := fun e => hturn.ne' (by rw [e, mul_zero])
        have hneg' : sheetTurn (P v) (P z) (P y) * sheetTurn (P v) (P z) (P x) < 0 := hneg
        nlinarith [mul_neg_of_pos_of_neg hturn hneg', mul_self_pos.2 hx0]
      · exfalso
        have hmem : ∀ b, ({v, z, side b} : Finset E) ∈ trianglesAt hS.finite {v, z} := fun b =>
          (mem_trianglesAt _).2 ⟨⟨(hside b).1, (hside b).2.1⟩, by intro u; simp; tauto⟩
        have hxm : ({v, z, x} : Finset E) ∈ trianglesAt hS.finite {v, z} :=
          (mem_trianglesAt _).2 ⟨⟨hf₁, hxc⟩, by intro u; simp; tauto⟩
        have hthird : ∀ {a b : E}, ({v, z, a} : Finset E).card = 3 →
            ({v, z, a} : Finset E) = {v, z, b} → a = b := fun {a b} hc e => by
          have hm : a ∈ ({v, z, b} : Finset E) := e ▸ (by simp)
          rcases Finset.mem_insert.1 hm with e' | hm
          · have : ({v, z, a} : Finset E) = {v, z} := by rw [e']; ext; simp; tauto
            rw [this] at hc
            linarith [Finset.card_le_two (a := v) (b := z)]
          rcases Finset.mem_insert.1 hm with e' | hm
          · have : ({v, z, a} : Finset E) = {v, z} := by rw [e']; ext; simp
            rw [this] at hc
            linarith [Finset.card_le_two (a := v) (b := z)]
          exact Finset.mem_singleton.1 hm
        have hne : side true ≠ side false := fun e => by
          have h1 := (hside true).2.2.2 0 0 1 le_rfl le_rfl one_pos (by norm_num)
          have h2 := (hside false).2.2.2 0 0 1 le_rfl le_rfl one_pos (by norm_num)
          rw [e] at h1
          have := eq_of_sideCoord h1.2.ne h1.1 h2.1
          simp [Canon.CraneYetter.sideSign] at this
          linarith
        have hsub : ({{v, z, x}, {v, z, side true}, {v, z, side false}} : Finset (Finset E)) ⊆
            trianglesAt hS.finite {v, z} := by
          simp [Finset.insert_subset_iff, hxm, hmem]
        have := Finset.card_le_card hsub
        rw [hd, Finset.card_insert_of_notMem, Finset.card_pair] at this
        · omega
        · exact fun e => hne (hthird (hside true).2.1 e)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun e => (hside true).2.2.1 (hthird (hside true).2.1 e.symm),
            fun e => (hside false).2.2.1 (hthird (hside false).2.1 e.symm)⟩
  intro t' _ _ hv' hlink p hp hpt hpε
  have hg := hclosed _ hlink
  rw [Finset.insert_erase hv'] at hg
  refine ⟨hA.frame, fun x hx => hg.1 x (by rw [← hpt]; simpa using hx), ?_⟩
  simpa [hpε] using hg.2 p hp hpt

end Canon.ShadowRow

end
