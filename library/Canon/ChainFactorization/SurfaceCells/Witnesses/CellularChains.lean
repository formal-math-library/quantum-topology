/-
The chains of cells are the cellular chains of the space of surfaces made of discs and annuli.
-/
import Canon.ChainFactorization.SurfaceCells.Sanity
import Canon.ChainFactorization.SurfaceCells.Witnesses.NodalSurface
import Canon.Lemmas.Supplements.CellularChains.Exchange
import Canon.Lemmas.Supplements.CellularChains.Lines
import Canon.Lemmas.Supplements.CellularChains.Positions
import Canon.Lemmas.Supplements.CellularChains.Signs
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Homeomorph.Quotient

/-!
# The cellular chains of the space of surfaces made of discs and annuli

## Main results

* `Supplements.CellularSpace.nonempty_openCell_homeomorph`
* `Supplements.CellularSpace.exists_cellularChains_equiv`
-/

noncomputable section

open ChainFactorization CellItem Module AlgebraicTopology Set
open Complex.UnitDisc
open scoped ComplexConjugate

universe u v

namespace Supplements.CellularSpace

variable {L : Type u} {W CI OI OO : Type} {α β : OpenClosedBoundary L}

attribute [local instance] fibreAddCommGroup fibreModule

/-- The pieces and special points are those of a nodal surface. -/
theorem isSlotModel {l : CellList α β} (hl : l.IsNodal) :
    IsSlotModel l (fun i => piece (l.get i)) (IsSlot l) where
  nodup := hl.ends_perm.nodup_iff.2 hl.nodup_slots
  exists_slot x hx a ha :=
    mem_slots_iff.1 (hl.ends_perm.subset (List.mem_flatMap.2 ⟨x, hx, ha⟩))
  unique h := h.unique hl
  eq_of_slot h := h.eq
  norm_slot := fun ⟨k, _, hz⟩ => by rw [hz, Circle.norm_coe]
  piece i := by
    cases l.get i <;> first | rfl | (ext; simp [piece, isPiece, isRow])

/-- The two ways to say that items agree up to first slots and directions. -/
theorem agrees_of_same {x y : CellItem L W CI OI OO} (h : Same x y) : Agrees x y := by
  cases h with
  | refl => exact .inl rfl
  | turn h => exact .inr (.inl ⟨_, _, h, rfl, rfl⟩)
  | flip => exact .inr (.inr ⟨_, _, rfl, rfl⟩)

section Lines

variable (K : Type v) [CommRing K] (d : ℤ)

/-- The generator of the fibre of `det^d` that an order of the items gives. -/
def lineGenerator {l : CellList α β} (hl : l.IsNodal) {T : List (Fin l.length)}
    (hT : T.Nodup ∧ ∀ i, i ∈ T) : Fibre K d l :=
  have := t1Space hl
  (isSlotModel hl).generator K d hT

/-- The first slot of an item lies at `1`. -/
theorem isSlot_one {l : CellList α β} {i : Fin l.length} {p : ℕ × Option L}
    {t : List (ℕ × Option L)} (h : (l.get i).word = p :: t) (h1 : (1 : ℂ) ∈ piece (l.get i)) :
    IsSlot l p.1 ⟨i, 1, h1⟩ :=
  ⟨⟨0, by rw [h]; simp⟩, by rw [List.get_eq_getElem, List.getElem_of_eq h]; rfl, by simp⟩

/-- An isomorphism does not turn annuli. -/
theorem turn_annulus {l l' : CellList α β} (hl : l.IsNodal) (hl' : l'.IsNodal) {σ : Equiv.Perm ℕ}
    {i : Fin l.length} {j : Fin l'.length} (h : Same ((l.get i).mapSlots σ) (l'.get j)) {ζ : Circle}
    (hζ : ∀ z : piece (l.get i), ∃ z' : piece (l'.get j), (z' : ℂ) = ζ * z ∧
      ∀ a, IsSlot l a ⟨i, z⟩ → IsSlot l' (σ a) ⟨j, z'⟩) (hi : piece (l.get i) = Ring) :
    ζ = 1 := by
  have h1 : (1 : ℂ) ∈ piece (l.get i) := hi.ge (show (1 : ℂ) ∈ Ring by norm_num)
  have hx := l.get_mem i
  have hann : ∃ c w, l.get i = annulus c w ∧ l'.get j = annulus c (w.map (Prod.map σ id)) := by
    clear hζ
    generalize l.get i = x at *
    generalize l'.get j = y at *
    cases x with
    | annulus c w => exact ⟨c, w, rfl, by cases h; rfl⟩
    | freeDisc | disc =>
      have := hi.le (show (0 : ℂ) ∈ {z : ℂ | ‖z‖ ≤ 1} by simp)
      norm_num at this
    | edge | closedIn | openIn | openOut => exact absurd h1 (notMem_empty _)
  obtain ⟨c, w, hw, hw'⟩ := hann
  obtain ⟨p, t, rfl⟩ := List.exists_cons_of_ne_nil (hl.annulus_ne_nil c w (hw ▸ hx))
  have h1' : (1 : ℂ) ∈ piece (l'.get j) := by
    rw [hw']
    exact (show (1 : ℂ) ∈ Ring by norm_num)
  obtain ⟨z', hz', hs⟩ := hζ ⟨1, h1⟩
  have := (hs p.1 (isSlot_one (by rw [hw]; rfl) h1)).unique hl'
    (isSlot_one (p := (σ p.1, p.2)) (t := t.map (Prod.map σ id)) (by rw [hw']; rfl) h1')
  cases this
  exact Circle.ext (by simpa using hz'.symm)

/-- Isomorphisms respect the generators up to a sign for every node that they reverse. -/
theorem pull_lineGenerator {l l' : CellList α β} (hl : l.IsNodal) (hl' : l'.IsNodal)
    {σ : Equiv.Perm ℕ} {f : NodalSurface l ≃ₜ NodalSurface l'} {e : Fin l.length ≃ Fin l'.length}
    {ζ : Fin l.length → Circle} (he : ∀ i, Same ((l.get i).mapSlots σ) (l'.get (e i)))
    (hζ : ∀ i (z : piece (l.get i)), ∃ z' : piece (l'.get (e i)), (z' : ℂ) = ζ i * z ∧
      f (Quot.mk _ ⟨i, z⟩) = Quot.mk _ ⟨e i, z'⟩ ∧
        ∀ a, IsSlot l a ⟨i, z⟩ → IsSlot l' (σ a) ⟨e i, z'⟩)
    (him : f '' outgoing l = outgoing l') {T : List (Fin l.length)}
    (hT : T.Nodup ∧ ∀ i, i ∈ T) (hU : (T.map e).Nodup ∧ ∀ i, i ∈ T.map e) :
    Fibre.pull K d f him (lineGenerator K d hl' hU) =
      ((((∏ i, flipSign ((l.get i).mapSlots σ) (l'.get (e i))) ^ d : ℤˣ) : ℤ) : K) •
        lineGenerator K d hl hT := by
  have hq := isQuis_homeomorph f him
  choose g hg hfg hs using hζ
  have := t1Space hl
  have := t1Space hl'
  refine (isSlotModel hl).pull_generator K d (isSlotModel hl') σ e
    (fun i => agrees_of_same (he i)) ⟨fun x => ⟨e x.1, g x.1 x.2⟩, ?_⟩ (fun _ => rfl)
    (fun {a x} h => hs x.1 x.2 a h) (fun x hx => ?_)
    (isLineIso_homeomorph f him) hq (fun x => hfg x.1 x.2) hT hU
  · refine continuous_sigma fun i => ?_
    have : Continuous (g i) := continuous_induced_rng.2 (by
      simp only [Function.comp_def, hg]
      fun_prop)
    exact (continuous_sigmaMk (σ := fun i => piece (l'.get i))).comp this
  · change (g x.1 x.2 : ℂ) = x.2
    rw [hg, turn_annulus hl hl' (he x.1) (fun z => ⟨g x.1 z, hg _ _, hs _ _⟩) hx, Circle.coe_one,
      one_mul]

end Lines

/-- The motions of an item are the common zeros of its forms. -/
theorem mem_motions {x : CellItem L W CI OI OO} {v : ℕ → ℝ} :
    v ∈ motions x ↔ ∀ f ∈ itemForms x, f v = 0 := by
  cases x with
  | disc w => exact forall_itemForms_disc.symm
  | annulus c w => exact forall_itemForms_annulus.symm
  | freeDisc | edge | closedIn | openIn | openOut => simp [motions, itemForms]

/-- The motions of a surface are the common zeros of the forms of its items. -/
theorem mem_iInf_motions {l : CellList α β} {v : ℕ → ℝ} :
    v ∈ ⨅ x ∈ l, motions x ↔ ∀ x ∈ l, ∀ f ∈ itemForms x, f v = 0 := by
  simp only [Submodule.mem_iInf, mem_motions]

/-- The natural order of the items. -/
theorem isOrder_finRange (n : ℕ) : (List.finRange n).Nodup ∧ ∀ i, i ∈ List.finRange n :=
  ⟨List.nodup_finRange n, List.mem_finRange⟩

/-- The items in some order. -/
theorem perm_of_order {l : CellList α β} {T : List (Fin l.length)} (hT : T.Nodup ∧ ∀ i, i ∈ T) :
    (T.map l.get).Perm l := by
  have h : T.Perm (List.finRange l.length) :=
    (List.perm_ext_iff_of_nodup hT.1 (List.nodup_finRange _)).2 fun i => by simp [hT.2]
  simpa only [List.map_get_finRange] using h.map l.get

variable {d m : ℤ}

/-- The degree of a cell is its dimension plus that of the line `det^d`. -/
theorem dim_add_detDegree {l : CellList α β} (hl : l.IsNodal) {n : ℕ}
    (b : Basis (Fin n) ℝ (Tangent l)) : n + d * detDegree l = l.degree d := by
  obtain ⟨b'⟩ := nonempty_basis hl.nodup_slots fun v => mem_iInf_motions (l := l)
  have hn : n = (l.flatMap itemForms).length := Fin.equiv_iff_eq.1 ⟨b.indexEquiv b'⟩
  have hdim : ((l.flatMap itemForms).length : ℤ) = (l.map cellDim).sum := by
    rw [List.length_flatMap, Nat.cast_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun x hx =>
      length_itemForms fun c h => hl.annulus_ne_nil c [] (h ▸ hx) rfl)
  have := t1Space hl
  have hdet : detDegree l = (l.map detCount).sum :=
    (congrArg (fun k : ℕ => (finrank ℤ (relativeCohomology ℤ (NodalSurface l) ℤ ∅ 0) -
      finrank ℤ (relativeCohomology ℤ (NodalSurface l) ℤ ∅ 1) - k : ℤ))
        (ncard_outgoing hl).symm).trans (isSlotModel hl).eulerChar
  rw [hn, hdim, hdet, CellList.degree, ← List.sum_map_mul_left, ← List.sum_map_add]
  rfl

/-- Vectors that represent the frame of a cell. -/
def FramedCell.lifts (X : FramedCell d α β m) (j : Fin X.dim) : ℕ → ℝ :=
  (Submodule.Quotient.mk_surjective _ (X.frame j)).choose

theorem FramedCell.mk_lifts (X : FramedCell d α β m) (j : Fin X.dim) :
    Submodule.Quotient.mk (X.lifts j) = X.frame j :=
  (Submodule.Quotient.mk_surjective _ (X.frame j)).choose_spec

/-- The weight of a cell with an order of its items is a sign. -/
theorem weight_mul_self (X : FramedCell d α β m) {T : List (Fin X.surface.length)}
    (hT : T.Nodup ∧ ∀ i, i ∈ T) :
    weight d (T.map X.surface.get) X.lifts * weight d (T.map X.surface.get) X.lifts = 1 := by
  have hp := perm_of_order hT
  have h := formDet_ne_zero (l := T.map X.surface.get)
    (((hp.flatMap_right _).map Prod.fst).nodup_iff.2 X.isSurface.nodup_slots)
    (fun v => by simp only [mem_iInf_motions, hp.mem_iff]) X.frame X.mk_lifts
  have h1 : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by rw [← Units.val_mul, Int.units_mul_self]; rfl
  rw [weight, mul_mul_mul_comm, h1, one_mul]
  obtain h | h := h.lt_or_gt
  · rw [sign_neg h]
    rfl
  · rw [sign_pos h]
    rfl

/-- The degree of a framed cell is that of its list. -/
theorem FramedCell.degree_surface (X : FramedCell d α β m) : X.surface.degree d = m :=
  (dim_add_detDegree X.isSurface.toIsNodal X.frame).symm.trans X.degree_eq

/-- The list of the items in some order is a nodal surface of the same degree. -/
theorem isNodal_order (X : FramedCell d α β m) {T : List (Fin X.surface.length)}
    (hT : T.Nodup ∧ ∀ i, i ∈ T) :
    CellList.IsNodal (T.map X.surface.get : CellList α β) ∧
      CellList.degree (T.map X.surface.get : CellList α β) d = m :=
  ⟨X.isSurface.toIsNodal.of_perm (perm_of_order hT).symm,
    (((perm_of_order hT).map _).sum_eq).trans X.degree_surface⟩

variable (K : Type v) [CommRing K]

/-- The fibre is free on the generator of an order. -/
theorem bijective_lineGenerator {l : CellList α β} (hl : l.IsNodal) {T : List (Fin l.length)}
    (hT : T.Nodup ∧ ∀ i, i ∈ T) :
    Function.Bijective (LinearMap.toSpanSingleton K _ (lineGenerator K d hl hT)) :=
  have := t1Space hl
  (isSlotModel hl).bijective_smul_generator K d hT

/-- Properties of ordered lists that do not depend on exchanges of neighbours do not depend on the
order. -/
theorem of_perm {ι : Type*} {Q : List ι → Prop}
    (hQ : ∀ A B x y, Q (A ++ x :: y :: B) → Q (A ++ y :: x :: B)) {T U : List ι} (h : T.Perm U)
    (hT : Q T) : Q U := by
  suffices H : ∀ A, Q (A ++ T) → Q (A ++ U) from H [] hT
  clear hT
  induction h with
  | nil => exact fun _ => id
  | cons x _ ih => exact fun A hA => by simpa using ih (A ++ [x]) (by simpa using hA)
  | swap x y l => exact fun A => hQ A l y x
  | trans _ _ ih ih' => exact fun A hA => ih' A (ih A hA)

/-- The map from the fibre of `det^d` at a framed cell to chains. -/
def cellMap (X : FramedCell d α β m) :
    Fibre K d X.surface →ₗ[K] NodalGroup K d α β m :=
  (LinearMap.toSpanSingleton K _ ((weight d X.surface X.lifts : K) • nodalClass K d m X.surface)) ∘ₗ
    (LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _
      (lineGenerator K d X.isSurface.toIsNodal (isOrder_finRange _)))
        (bijective_lineGenerator K _ _)).symm.toLinearMap

/-- Signs are their own inverses. -/
theorem units_smul_smul {M : Type*} [AddCommGroup M] [Module K M] (u : ℤˣ) (x : M) :
    ((u : ℤ) : K) • ((u : ℤ) : K) • x = x := by
  rw [smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

/-- A rule for signs. -/
theorem smul_cancel {M : Type*} [AddCommGroup M] [Module K M] {c e : ℤˣ} {w w' : ℤ}
    (hw : c * w = e * w') {x y : M} (h : ((c : ℤ) : K) • x = (w : K) • ((e : ℤ) : K) • y) :
    x = (w' : K) • y := by
  have he : (e : ℤ) * e = 1 := by rw [← Units.val_mul, Int.units_mul_self]; rfl
  rw [← units_smul_smul K c x, h, smul_smul, smul_smul, ← Int.cast_mul, ← Int.cast_mul]
  congr 2
  linear_combination e * hw + w' * he

/-- The generators of two orders that differ in two neighbours agree up to a sign. -/
theorem lineGenerator_exchange {l : CellList α β} (hl : l.IsNodal) {A B : List (Fin l.length)}
    {x y : Fin l.length} (hT : (A ++ x :: y :: B).Nodup ∧ ∀ i, i ∈ A ++ x :: y :: B)
    (hU : (A ++ y :: x :: B).Nodup ∧ ∀ i, i ∈ A ++ y :: x :: B) :
    lineGenerator K d hl hT = (((((-1) ^ ((isPiece (l.get x)).toNat *
      (isPiece (l.get y)).toNat + (isRow (l.get x)).toNat *
        (isRow (l.get y)).toNat)) ^ d : ℤˣ) : ℤ) : K) • lineGenerator K d hl hU :=
  have := t1Space hl
  (isSlotModel hl).generator_exchange K d hT hU

/-- The number of forms of an item is the dimension of its cell. -/
theorem length_itemForms_get {l : CellList α β} (hl : l.IsNodal) (i : Fin l.length) :
    ((itemForms (l.get i)).length : ℤ) = (l.get i).cellDim :=
  length_itemForms fun c h => hl.annulus_ne_nil c [] (h ▸ l.get_mem i) rfl

/-- The value at the generator of an order is the chain of the ordered list, up to the weight. -/
theorem cellMap_lineGenerator (X : FramedCell d α β m) {T : List (Fin X.surface.length)}
    (hT : T.Nodup ∧ ∀ i, i ∈ T) : cellMap K X (lineGenerator K d X.isSurface.toIsNodal hT) =
      (weight d (T.map X.surface.get) X.lifts : K) • nodalClass K d m (T.map X.surface.get) := by
  have hl := X.isSurface.toIsNodal
  let Q (T : List (Fin X.surface.length)) : Prop :=
    ∀ hT : T.Nodup ∧ ∀ i, i ∈ T, cellMap K X (lineGenerator K d hl hT) =
      (weight d (T.map X.surface.get) X.lifts : K) • nodalClass K d m (T.map X.surface.get)
  refine of_perm (Q := Q) (fun A B x y H hT => ?_)
    ((List.perm_ext_iff_of_nodup (List.nodup_finRange _) hT.1).2 fun i => by simp [hT.2])
    (fun _ => ?_) hT
  · have hp := (List.Perm.swap y x B).append_left A
    have hU : (A ++ x :: y :: B).Nodup ∧ ∀ i, i ∈ A ++ x :: y :: B :=
      ⟨hp.nodup_iff.2 hT.1, fun i => hp.mem_iff.2 (hT.2 i)⟩
    have hn := isNodal_order X hU
    rw [List.map_append, List.map_cons, List.map_cons] at hn
    have hw := weight_exchange d (A.map X.surface.get) (B.map X.surface.get)
      (length_itemForms_get hl x) (length_itemForms_get hl y) X.lifts
    have hc := nodalClass_eq_of_relation (K := K) hn (.exchange _ _ _ _)
    have hg := lineGenerator_exchange K (d := d) hl hU hT
    have h₁ := H hU
    rw [List.map_append, List.map_cons, List.map_cons] at h₁ ⊢
    rw [hg, map_smul, hc] at h₁
    exact smul_cancel K hw h₁
  · rw [List.map_get_finRange, cellMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (LinearEquiv.symm_apply_eq _).2 (LinearMap.toSpanSingleton_apply_one K _ _).symm,
      LinearMap.toSpanSingleton_apply_one]

/-- Isomorphic surfaces have lists that agree, in corresponding orders. -/
theorem forall₂_agrees {l l' : CellList α β} {σ : Equiv.Perm ℕ} {e : Fin l.length ≃ Fin l'.length}
    (he : ∀ i, Same ((l.get i).mapSlots σ) (l'.get (e i))) (T : List (Fin l.length)) :
    List.Forall₂ Agrees ((T.map l.get).map (mapSlots σ)) ((T.map e).map l'.get) := by
  rw [List.map_map, List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
    List.forall₂_same]
  exact fun i _ => agrees_of_same (he i)

/-- The determinant of an isomorphism on the tangent spaces, and the signs of the lists. -/
theorem sign_mul_weight {X Y : FramedCell d α β m} {σ : Equiv.Perm ℕ}
    {e : Fin X.surface.length ≃ Fin Y.surface.length}
    (he : ∀ i, Same ((X.surface.get i).mapSlots σ) (Y.surface.get (e i))) (hk : Y.dim = X.dim)
    {v : Fin Y.dim → ℕ → ℝ} (hv : ∀ j, Submodule.Quotient.mk (v j) = X.frame (j.cast hk))
    {T : List (Fin X.surface.length)} (hT : T.Nodup ∧ ∀ i, i ∈ T)
    (hU : (T.map e).Nodup ∧ ∀ i, i ∈ T.map e) {ρ : ℤˣ}
    (hρ : ∀ v : Fin Y.dim → ℕ → ℝ, formDet (((T.map e).map Y.surface.get).flatMap itemForms) v =
      (ρ : ℤ) * formDet (((T.map X.surface.get).map (mapSlots σ)).flatMap itemForms) v) :
    SignType.sign (Y.frame.det fun j => Submodule.Quotient.mk (v j ∘ σ.symm)) *
      weight d ((T.map e).map Y.surface.get) Y.lifts =
        ρ * weight d (T.map X.surface.get) X.lifts := by
  have h₁ : formDet (((T.map e).map Y.surface.get).flatMap itemForms) (fun j => v j ∘ σ.symm) =
      (Y.frame.det fun j => Submodule.Quotient.mk (v j ∘ σ.symm)) *
        formDet (((T.map e).map Y.surface.get).flatMap itemForms) Y.lifts := by
    refine formDet_eq _ (fun v hv f hf => ?_) Y.frame Y.mk_lifts _
    obtain ⟨x, hx, hf⟩ := List.mem_flatMap.1 hf
    exact mem_iInf_motions.1 hv x ((perm_of_order hU).mem_iff.1 hx) f hf
  have h₂ : formDet ((T.map X.surface.get).flatMap itemForms) v =
      formDet ((T.map X.surface.get).flatMap itemForms) X.lifts := by
    have h := formDet_eq ((T.map X.surface.get).flatMap itemForms)
      (fun v hv f hf => by
        obtain ⟨x, hx, hf⟩ := List.mem_flatMap.1 hf
        exact mem_iInf_motions.1 hv x ((perm_of_order hT).mem_iff.1 hx) f hf)
      (X.frame.reindex (finCongr hk.symm)) (v := v) (fun j => by simpa using hv j)
      fun j => X.lifts (j.cast hk)
    rw [formDet_cast] at h
    rw [h, show (fun j => Submodule.Quotient.mk (X.lifts (j.cast hk))) =
      X.frame.reindex (finCongr hk.symm) from funext fun j => by simp [X.mk_lifts], Basis.det_self,
      one_mul]
  have h₃ : crossSign d ((T.map e).map Y.surface.get) =
      crossSign d (T.map X.surface.get) := by
    refine crossSign_congr d ?_
    rw [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun i _ => ⟨(agrees_of_same (he i)).isPiece_eq.trans (isPiece_mapSlots σ _),
      (agrees_of_same (he i)).isRow_eq.trans (isRow_mapSlots σ _),
      (agrees_of_same (he i)).length_itemForms_eq.trans
        (length_itemForms_mapSlots σ _)⟩
  rw [hρ, formDet_mapSlots, h₂] at h₁
  have h₄ := congrArg (fun r : ℝ => ((SignType.sign r : SignType) : ℤ)) h₁
  have hρ' : ((SignType.sign ((ρ : ℤ) : ℝ) : SignType) : ℤ) = ρ := by
    obtain rfl | rfl := Int.units_eq_one_or ρ <;> simp
  simp only [sign_mul, SignType.coe_mul, hρ'] at h₄
  rw [weight, weight, h₃]
  linear_combination -(crossSign d (T.map X.surface.get) : ℤ) * h₄

/-- Orders of the items correspond to each other. -/
theorem isOrder_map {l l' : CellList α β} (e : Fin l.length ≃ Fin l'.length)
    {T : List (Fin l.length)} (hT : T.Nodup ∧ ∀ i, i ∈ T) :
    (T.map e).Nodup ∧ ∀ i, i ∈ T.map e :=
  ⟨hT.1.map e.injective, fun i => List.mem_map.2 ⟨e.symm i, hT.2 _, e.apply_symm_apply i⟩⟩

/-- The map to chains respects isomorphisms. -/
theorem cellMap_eq {X Y : FramedCell d α β m} {σ : Equiv.Perm ℕ}
    {f : NodalSurface X.surface ≃ₜ NodalSurface Y.surface} (hi : IsIso X.surface Y.surface σ f)
    (h : f '' outgoing X.surface = outgoing Y.surface) (hk : Y.dim = X.dim)
    {v : Fin Y.dim → ℕ → ℝ} (hv : ∀ j, Submodule.Quotient.mk (v j) = X.frame (j.cast hk))
    (s : Fibre K d Y.surface) :
    cellMap K Y s =
      ((SignType.sign (Y.frame.det fun j => Submodule.Quotient.mk (v j ∘ σ.symm)) : ℤ) : K) •
        cellMap K X (Fibre.pull K d f h s) := by
  obtain ⟨e, ζ, he, hζ⟩ := hi
  have hT := isOrder_finRange X.surface.length
  have hU := isOrder_map e hT
  obtain ⟨r, rfl⟩ := (bijective_lineGenerator K (d := d) Y.isSurface.toIsNodal hU).2 s
  have hn := isNodal_order X hT
  have hr := CellRelation.rename (d := d) ((List.finRange X.surface.length).map X.surface.get) σ
  obtain ⟨ρ, hρ, hc⟩ := exists_sign K (hr.isNodal hn.1 one_ne_zero)
    ((hr.degree_eq one_ne_zero).trans hn.2) (forall₂_agrees he (List.finRange X.surface.length))
  have hw := sign_mul_weight he hk hv hT hU fun v => hρ v
  rw [LinearMap.toSpanSingleton_apply, map_smul, map_smul, map_smul, smul_comm _ r,
    cellMap_lineGenerator K Y hU,
    pull_lineGenerator K d X.isSurface.toIsNodal Y.isSurface.toIsNodal he hζ h hT hU, map_smul,
    cellMap_lineGenerator K X hT, nodalClass_eq_of_relation hn hr, hc]
  congr 1
  have hz : (List.zipWith flipSign
      (((List.finRange X.surface.length).map X.surface.get).map (mapSlots σ))
      (((List.finRange X.surface.length).map e).map Y.surface.get)).prod =
        ∏ i, flipSign ((X.surface.get i).mapSlots σ) (Y.surface.get (e i)) := by
    rw [List.map_map, List.map_map, List.zipWith_map, List.zipWith_self, Fin.prod_univ_def]
    rfl
  have hx := weight_mul_self X hT
  have hy := weight_mul_self Y hU
  rw [hz, smul_smul, smul_smul, smul_smul, smul_smul]
  generalize (∏ i, flipSign ((X.surface.get i).mapSlots σ)
    (Y.surface.get (e i))) ^ d = F at *
  generalize weight d (((List.finRange X.surface.length).map e).map Y.surface.get) Y.lifts = a at *
  generalize weight d ((List.finRange X.surface.length).map X.surface.get) X.lifts = b at *
  generalize ((SignType.sign (Y.frame.det _) : SignType) : ℤ) = t at *
  have h1 : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by rw [← Units.val_mul, Int.units_mul_self]; rfl
  have key : a = t * F * b * 1 * (ρ * F) := by
    linear_combination (-t * b * ρ) * h1 F + t * hw + a * t ^ 2 * hy - a * (t * a + ρ * b) * hw -
      a * ρ ^ 2 * hx - a * h1 ρ
  congr 1
  rw [key]
  push_cast
  ring

open Classical in
/-- The chains of the space as chains of nodal surfaces. -/
def toNodal : CellularChains K d α β m →ₗ[K] NodalGroup K d α β m :=
  Submodule.liftQ _ (DirectSum.toModule K _ _ (cellMap K)) (by
    rw [isomorphisms, Submodule.span_le]
    rintro _ ⟨X, Y, hk, σ, f, h, v, s, hi, hv, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, framedChain, framedChain,
      DirectSum.toModule_lof, DirectSum.toModule_lof, cellMap_eq K hi h hk hv, sub_self])

/-- The value at a framed cell. -/
theorem toNodal_mk (X : FramedCell d α β m) (s : Fibre K d X.surface) :
    (toNodal K : CellularChains K d α β m →ₗ[K] NodalGroup K d α β m)
      (Submodule.Quotient.mk (framedChain K X s)) = cellMap K X s := by
  classical
  exact DirectSum.toModule_lof K (φ := cellMap K) X s

/-- An isomorphism carries the chains of one framed cell to those of the other. -/
theorem mk_framedChain {X Y : FramedCell d α β m} (hk : Y.dim = X.dim) {σ : Equiv.Perm ℕ}
    {f : NodalSurface X.surface ≃ₜ NodalSurface Y.surface}
    (h : f '' outgoing X.surface = outgoing Y.surface) {v : Fin Y.dim → ℕ → ℝ}
    (hi : IsIso X.surface Y.surface σ f)
    (hv : ∀ j, Submodule.Quotient.mk (v j) = X.frame (j.cast hk))
    (s : Fibre K d Y.surface) :
    (Submodule.Quotient.mk (framedChain K Y s) : CellularChains K d α β m) =
      ((SignType.sign (Y.frame.det fun j => Submodule.Quotient.mk (v j ∘ σ.symm)) : ℤ) : K) •
        Submodule.Quotient.mk (framedChain K X (Fibre.pull K d f h s)) := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨X, Y, hk, σ, f, h, v, s, hi, hv, rfl⟩

/-- The chain of a surface with an order of its items. -/
def orderedChain (X : FramedCell d α β m) {T : List (Fin X.surface.length)}
    (hT : T.Nodup ∧ ∀ i, i ∈ T) : CellularChains K d α β m :=
  (weight d (T.map X.surface.get) X.lifts : K) •
    Submodule.Quotient.mk (framedChain K X (lineGenerator K d X.isSurface.toIsNodal hT))

/-- An exchange of two neighbours changes the chain by the sign of their degrees. -/
theorem orderedChain_exchange (X : FramedCell d α β m) {A B : List (Fin X.surface.length)}
    {x y : Fin X.surface.length} (hT : (A ++ x :: y :: B).Nodup ∧ ∀ i, i ∈ A ++ x :: y :: B)
    (hU : (A ++ y :: x :: B).Nodup ∧ ∀ i, i ∈ A ++ y :: x :: B) :
    orderedChain K X hT =
      ((((X.surface.get x).degree d * (X.surface.get y).degree d).negOnePow : ℤ) : K) •
        orderedChain K X hU := by
  have hl := X.isSurface.toIsNodal
  have hw := weight_exchange d (A.map X.surface.get) (B.map X.surface.get)
    (length_itemForms_get hl x) (length_itemForms_get hl y) X.lifts
  rw [orderedChain, orderedChain, lineGenerator_exchange K hl hT hU, map_smul,
    Submodule.Quotient.mk_smul, smul_smul, smul_smul, ← Int.cast_mul, ← Int.cast_mul,
    List.map_append, List.map_append, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    ← hw, mul_comm]

/-- The number of forms of a list. -/
theorem length_flatMap_itemForms (l : List (CellItem L W CI OI OO)) :
    (l.flatMap itemForms).length = ∑ i, (itemForms (l.get i)).length := by
  rw [List.length_flatMap, Fin.sum_univ_def]
  conv_lhs => rw [← l.map_get_finRange, List.map_map]
  rfl

/-- Isomorphic cells have the same dimension. -/
theorem dim_eq {X Y : FramedCell d α β m} {σ : Equiv.Perm ℕ}
    {e : Fin X.surface.length ≃ Fin Y.surface.length}
    (he : ∀ i, Same ((X.surface.get i).mapSlots σ) (Y.surface.get (e i))) : Y.dim = X.dim := by
  have h (X : FramedCell d α β m) : X.dim = ∑ i, (itemForms (X.surface.get i)).length := by
    obtain ⟨b⟩ := nonempty_basis X.isSurface.nodup_slots
      fun v => mem_iInf_motions (l := X.surface)
    rw [← length_flatMap_itemForms]
    exact Fin.equiv_iff_eq.1 ⟨X.frame.indexEquiv b⟩
  rw [h, h, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => (agrees_of_same (he i)).length_itemForms_eq.trans
    (length_itemForms_mapSlots σ _)

/-- The positions of the special points of one component are an open ball. -/
theorem nonempty_positions_homeomorph {x : CellItem L W CI OI OO} (hx : ∀ c, x ≠ annulus c []) :
    Nonempty (Positions x ≃ₜ (Fin (itemForms x).length → ℝ)) := by
  have hl := length_itemForms hx
  have key {n : ℕ} (h : (itemForms x).length = n) (H : Nonempty (Positions x ≃ₜ (Fin n → ℝ))) :
      Nonempty (Positions x ≃ₜ (Fin (itemForms x).length → ℝ)) := h ▸ H
  have hd (n : ℕ) : Nonempty (Quot (fun z w : {z : Fin n → Circle // ∃ θ : Fin n → ℝ,
      StrictMono θ ∧ (∀ i j, θ i < θ j + 2 * Real.pi) ∧ ∀ k, z k = Circle.exp (θ k)} =>
        ∃ f ∈ {f : ℂ → ℂ | ∃ (c : Circle) (a : 𝔻), ∀ z, f z = c * ((z - a) /
          (1 - conj (a : ℂ) * z))}, ∀ k, (w.1 k : ℂ) = f (z.1 k)) ≃ₜ (Fin (n - 3) → ℝ)) := by
    refine (BoundaryPositions.nonempty_homeomorph_disc n).map fun e =>
      (Homeomorph.Quot.congrRight fun z w => ⟨?_, ?_⟩).trans e
    · rintro ⟨f, ⟨c, a, hf⟩, h⟩
      exact ⟨c, a, fun k => (h k).trans (hf _)⟩
    · rintro ⟨c, a, h⟩
      exact ⟨_, ⟨c, a, fun _ => rfl⟩, h⟩
  have ha (n : ℕ) : Nonempty (Quot (fun z w : {z : Fin (n + 1) → Circle // ∃ θ : Fin (n + 1) → ℝ,
      StrictMono θ ∧ (∀ i j, θ i < θ j + 2 * Real.pi) ∧ ∀ k, z k = Circle.exp (θ k)} =>
        ∃ f ∈ {f : ℂ → ℂ | ∃ c : Circle, ∀ z, f z = c * z}, ∀ k, (w.1 k : ℂ) = f (z.1 k)) ≃ₜ
          (Fin n → ℝ)) := by
    refine (BoundaryPositions.nonempty_homeomorph_annulus n).map fun e =>
      .trans (Homeomorph.Quot.congr ⟨⟨fun z => ⟨(z.1 0, z.1), z.2, rfl⟩, fun x => ⟨x.1.2, x.2.1⟩,
        fun _ => rfl, fun x => Subtype.ext (Prod.ext x.2.2 rfl)⟩, ?_, ?_⟩ fun z w => ⟨?_, ?_⟩) e
    · exact (((continuous_apply 0).comp continuous_subtype_val).prodMk
        continuous_subtype_val).subtype_mk _
    · exact (continuous_snd.comp continuous_subtype_val).subtype_mk _
    · rintro ⟨f, ⟨c, hf⟩, h⟩
      have h k : w.1 k = c * z.1 k := Circle.ext ((h k).trans (hf _))
      exact ⟨c, h 0, h⟩
    · rintro ⟨c, -, h⟩
      exact ⟨_, ⟨c, fun _ => rfl⟩, fun k => congrArg _ (h k)⟩
  cases x with
  | disc w => exact key (by simpa [cellDim] using hl) (hd w.length)
  | annulus c w =>
    obtain _ | ⟨p, w⟩ := w
    · exact (hx c rfl).elim
    · exact key (by simpa [cellDim] using hl) (ha w.length)
  | freeDisc | edge | closedIn | openIn | openOut => exact hd 0

/-- The cell of a surface is an open ball of the dimension of its tangent space. -/
theorem nonempty_openCell_homeomorph {l : CellList α β} (hl : l.IsNodal) {n : ℕ}
    (b : Basis (Fin n) ℝ (Tangent l)) : Nonempty (OpenCell l ≃ₜ (Fin n → ℝ)) := by
  obtain ⟨b'⟩ := nonempty_basis hl.nodup_slots fun v => mem_iInf_motions (l := l)
  have hn : n = (l.flatMap itemForms).length := Fin.equiv_iff_eq.1 ⟨b.indexEquiv b'⟩
  have e i := (nonempty_positions_homeomorph (x := l.get i) fun c h =>
    hl.annulus_ne_nil c [] (h ▸ List.get_mem l i) rfl).some
  refine ⟨(Homeomorph.piCongrRight e).trans
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) ?_).toHomeomorph⟩
  rw [finrank_pi_fintype, finrank_fin_fun, hn, length_flatMap_itemForms]
  simp only [finrank_fin_fun]

/-- Lists that agree up to names of slots, first slots of discs and directions of edges give the
same chain, up to signs. -/
theorem orderedChain_eq {X Y : FramedCell d α β m} {σ : Equiv.Perm ℕ}
    {U : List (Fin Y.surface.length)} (hU : U.Nodup ∧ ∀ i, i ∈ U)
    (h : List.Forall₂ Same (X.surface.map (mapSlots σ)) (U.map Y.surface.get)) {ρ : ℤˣ}
    (hρ : ∀ {n : ℕ} (v : Fin n → ℕ → ℝ), formDet ((U.map Y.surface.get).flatMap itemForms) v =
      (ρ : ℤ) * formDet ((X.surface.map (mapSlots σ)).flatMap itemForms) v) :
    orderedChain K Y hU = (((ρ * (List.zipWith flipSign
      (X.surface.map (mapSlots σ)) (U.map Y.surface.get)).prod ^ d : ℤˣ) : ℤ) : K) •
        orderedChain K X (isOrder_finRange _) := by
  obtain ⟨e, he, rfl⟩ : ∃ e : Fin X.surface.length ≃ Fin Y.surface.length,
      (∀ i, Same ((X.surface.get i).mapSlots σ) (Y.surface.get (e i))) ∧
        (List.finRange X.surface.length).map e = U := by
    have hlen : X.surface.length = U.length := by simpa using h.length_eq
    refine ⟨(finCongr hlen).trans (hU.1.getEquivOfForallMemList U hU.2), fun i => ?_,
      List.ext_get (by simpa) fun n h₁ h₂ => by simp⟩
    simpa using (List.forall₂_iff_get.1 h).2 i (by simp) (by simp [← hlen])
  obtain ⟨f, ζ, hζ⟩ := exists_homeomorph e he
  have hX := X.isSurface.toIsNodal
  have hY := Y.isSurface.toIsNodal
  have hi : IsIso X.surface Y.surface σ f := ⟨e, ζ, he, hζ⟩
  have hT := isOrder_finRange X.surface.length
  have hk := dim_eq he
  have hv (j : Fin Y.dim) : Submodule.Quotient.mk (X.lifts (j.cast hk)) = X.frame (j.cast hk) :=
    X.mk_lifts _
  have hl : X.surface.map (mapSlots σ) =
      ((List.finRange X.surface.length).map X.surface.get).map (mapSlots σ) := by
    rw [List.map_get_finRange]
  have hw := sign_mul_weight he hk hv hT hU (ρ := ρ) fun v => by rw [← hl, hρ]
  have hz : (List.zipWith flipSign (X.surface.map (mapSlots σ))
      (((List.finRange X.surface.length).map e).map Y.surface.get)).prod =
        ∏ i, flipSign ((X.surface.get i).mapSlots σ) (Y.surface.get (e i)) := by
    rw [hl, List.map_map, List.map_map, List.zipWith_map, List.zipWith_self, Fin.prod_univ_def]
    rfl
  rw [orderedChain, mk_framedChain K hk (image_outgoing hX hY hi) hi hv,
    pull_lineGenerator K d hX hY he hζ _ hT hU, map_smul, Submodule.Quotient.mk_smul, orderedChain,
    hz, smul_smul, smul_smul, smul_smul]
  congr 1
  rw [← Int.cast_mul, mul_comm (weight _ _ _), hw]
  push_cast
  ring

/-- An oriented cell with a frame. -/
def standardCell (l : SurfaceCell d α β m) : FramedCell d α β m :=
  let b := (nonempty_basis l.2.1.nodup_slots fun _ => mem_iInf_motions (l := l.1)).some
  ⟨l.1, l.2.1, _, b, (dim_add_detDegree l.2.1.toIsNodal b).trans l.2.2⟩

/-- The chain of an oriented cell. -/
def orientedChain (l : SurfaceCell d α β m) : CellularChains K d α β m :=
  orderedChain K (standardCell l) (isOrder_finRange _)

/-- The chains of oriented cells whose lists agree up to names of slots, first slots of discs and
directions of edges. -/
theorem orientedChain_eq_of_same {l l' : SurfaceCell d α β m} {σ : Equiv.Perm ℕ}
    (h : List.Forall₂ Same (l.1.map (mapSlots σ)) l'.1) {ρ : ℤˣ}
    (hρ : ∀ {n : ℕ} (v : Fin n → ℕ → ℝ), formDet (l'.1.flatMap itemForms) v =
      (ρ : ℤ) * formDet ((l.1.map (mapSlots σ)).flatMap itemForms) v) :
    orientedChain K l' = (((ρ * (List.zipWith flipSign (l.1.map (mapSlots σ)) l'.1).prod ^ d : ℤˣ) :
      ℤ) : K) • orientedChain K l := by
  have hU : (List.finRange (standardCell l').surface.length).map (standardCell l').surface.get =
      l'.1 := List.map_get_finRange l'.1
  have := orderedChain_eq K (X := standardCell l) (Y := standardCell l') (σ := σ) (ρ := ρ)
    (isOrder_finRange _) (by rw [hU]; exact h) (fun v => by rw [hU]; exact hρ v)
  rw [hU] at this
  exact this

/-- The renaming that keeps every name. -/
theorem map_mapSlots_one (l : CellList α β) : l.map (mapSlots (1 : Equiv.Perm ℕ)) = l :=
  List.map_id'' (fun x => by cases x <;> simp [mapSlots]) l

/-- A list agrees with itself. -/
theorem forall₂_same (l : CellList α β) : List.Forall₂ Same l l :=
  List.forall₂_same.2 fun x _ => .refl x

/-- Between a list and itself no edge is reversed. -/
theorem prod_flipSign_self (l : CellList α β) : (List.zipWith flipSign l l).prod = 1 := by
  simp [List.zipWith_self, flipSign_self]

/-- A change of one item. -/
theorem orientedChain_eq_of_item {l l' : SurfaceCell d α β m} {pre post : CellList α β} {x y}
    (hl : l.1 = pre ++ x :: post) (hl' : l'.1 = pre ++ y :: post) (h : Same x y) {ρ : ℤˣ}
    (hρ : ∀ {n : ℕ} (v : Fin n → ℕ → ℝ), formDet (l'.1.flatMap itemForms) v =
      (ρ : ℤ) * formDet (l.1.flatMap itemForms) v) :
    orientedChain K l' = (((ρ * flipSign x y ^ d : ℤˣ) : ℤ) : K) • orientedChain K l := by
  rw [orientedChain_eq_of_same K (l := l) (σ := 1) (ρ := ρ), map_mapSlots_one, hl, hl',
    List.zipWith_append rfl, List.zipWith_cons_cons, List.prod_append, List.prod_cons,
    prod_flipSign_self, prod_flipSign_self, one_mul, mul_one]
  · rw [map_mapSlots_one, hl, hl']
    exact List.rel_append (forall₂_same _) (.cons h (forall₂_same _))
  · rwa [map_mapSlots_one]

/-- Chains of oriented cells respect changes of orientation. -/
theorem orientedChain_eq {l l' : SurfaceCell d α β m} {c : ℤ} (h : CellRelation d l.1 c l'.1) :
    orientedChain K l = (c : K) • orientedChain K l' := by
  suffices H : ∃ u : ℤˣ, c = u ∧ orientedChain K l' = ((u : ℤ) : K) • orientedChain K l by
    obtain ⟨u, rfl, hu⟩ := H
    rw [hu, units_smul_smul]
  obtain ⟨f, rfl, hl'⟩ | ⟨pre, post, x, y, hl, hl', rfl⟩ | ⟨pre, post, p, t, hl, hl', rfl⟩ |
    ⟨pre, post, a, b, hl, hl', rfl⟩ := (SurfaceCellsSanity.relation_iff_of_isSurface l.2.1).1 h
  · refine ⟨1, rfl, ?_⟩
    rw [orientedChain_eq_of_same K (l := l) (σ := f) (ρ := 1) (hl' ▸ forall₂_same _)
      (by simp [hl']), hl', prod_flipSign_self, one_zpow, mul_one]
  · have hf := (List.map_get_finRange l'.1).trans hl'
    obtain ⟨A, B, hAB, rfl, hB⟩ := List.map_eq_append_iff.1 hf
    obtain ⟨i, C, rfl, rfl, hC⟩ := List.map_eq_cons_iff.1 hB
    obtain ⟨j, B, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hC
    have hp : (List.finRange l'.1.length).Perm (A ++ j :: i :: B) := by
      rw [hAB]
      exact (List.Perm.swap j i B).append_left A
    have hU : (A ++ j :: i :: B).Nodup ∧ ∀ k, k ∈ A ++ j :: i :: B :=
      ⟨hp.nodup_iff.1 (List.nodup_finRange _), fun k => hp.mem_iff.1 (List.mem_finRange k)⟩
    have h₁ : ∀ T (hT : T.Nodup ∧ ∀ i, i ∈ T), T = A ++ i :: j :: B →
        orderedChain K (standardCell l') hT =
          (((((l'.1.get i).degree d * (l'.1.get j).degree d).negOnePow : ℤˣ) : ℤ) : K) •
            orderedChain K (standardCell l') hU := by
      rintro _ hT rfl
      exact orderedChain_exchange K (standardCell l') hT hU
    have hl : (standardCell l).surface.map (mapSlots (1 : Equiv.Perm ℕ)) =
        (A ++ j :: i :: B).map (standardCell l').surface.get := by
      rw [map_mapSlots_one]
      simp [hl, standardCell]
    refine ⟨((l'.1.get i).degree d * (l'.1.get j).degree d).negOnePow, by rw [mul_comm], ?_⟩
    have h₂ := orderedChain_eq K (X := standardCell l) (Y := standardCell l') (ρ := 1) hU
      (by rw [hl]; exact forall₂_same _) fun v => by rw [hl, Units.val_one]; simp
    rw [hl, prod_flipSign_self, one_zpow, mul_one, Units.val_one, Int.cast_one, one_smul] at h₂
    exact (h₁ _ _ hAB).trans (congrArg _ h₂)
  · refine ⟨(((p :: t).length - 3 : ℕ) : ℤ).negOnePow, rfl, ?_⟩
    rw [orientedChain_eq_of_item K hl hl' (.turn ⟨1, by simp⟩)
      (ρ := (((p :: t).length - 3 : ℕ) : ℤ).negOnePow)]
    · simp [flipSign]
    · intro n v
      rw [hl, hl']
      simp only [List.flatMap_append, List.flatMap_cons]
      rw [formDet_turn, rotationSign]
  · refine ⟨d.negOnePow, rfl, ?_⟩
    have hab : a ≠ b := by
      rintro rfl
      have hn := (List.nodup_flatMap.1
        (l.2.1.toIsNodal.ends_perm.nodup_iff.2 l.2.1.nodup_slots)).1 (edge a a) (by simp [hl])
      simp [ends] at hn
    rw [orientedChain_eq_of_item K hl hl' (.flip a b) (ρ := 1) (by simp [hl, hl', itemForms]),
      flipSign, if_neg hab, one_mul]
    rfl

/-- The chains of oriented cells as chains of the space. -/
def toSpace : CellGroup K d α β m →ₗ[K] CellularChains K d α β m :=
  (reorientations K d α β m).liftQ (Finsupp.linearCombination K (orientedChain K)) (by
    rw [reorientations, Submodule.span_le]
    rintro _ ⟨l, l', c, h, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, Finsupp.linearCombination_single,
      Finsupp.linearCombination_single, one_smul, one_smul, orientedChain_eq K h, sub_self])

/-- The value at an oriented cell. -/
theorem toSpace_single (l : SurfaceCell d α β m) :
    toSpace K (Submodule.Quotient.mk (Finsupp.single l 1)) = orientedChain K l := by
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

/-- The chains of the space as chains of nodal surfaces. -/
theorem toNodal_toSpace (x : CellGroup K d α β m) :
    toNodal K (toSpace K x) = ofStable K d α β m x := by
  refine DFunLike.congr_fun (f := toNodal K ∘ₗ toSpace K) (Submodule.linearMap_qext _
    (Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_)) x
  refine (congrArg (toNodal K) (toSpace_single K l)).trans
    (Eq.trans ?_ (FurtherTheory.Costello.ofStable_single K l).symm)
  have h := weight_mul_self (standardCell l) (isOrder_finRange _)
  rw [orientedChain, orderedChain, map_smul, toNodal_mk, cellMap_lineGenerator, smul_smul,
    ← Int.cast_mul, h, Int.cast_one, one_smul, List.map_get_finRange]
  rfl

/-- The chain of every framed cell is that of an oriented cell. -/
theorem orderedChain_mem_range (X : FramedCell d α β m) :
    orderedChain K X (isOrder_finRange _) ∈ LinearMap.range (toSpace K) := by
  let l : SurfaceCell d α β m := ⟨X.surface, X.isSurface, X.degree_surface⟩
  have hU : (standardCell l).surface.map (mapSlots (1 : Equiv.Perm ℕ)) =
      (List.finRange X.surface.length).map X.surface.get := by
    rw [map_mapSlots_one, List.map_get_finRange]
    rfl
  refine ⟨Submodule.Quotient.mk (Finsupp.single l 1), ?_⟩
  rw [toSpace_single, orderedChain_eq K (X := standardCell l) (ρ := 1) (isOrder_finRange _)
    (by rw [hU]; exact forall₂_same _) fun v => by rw [hU, Units.val_one]; simp, hU,
    prod_flipSign_self, one_zpow, mul_one, Units.val_one, Int.cast_one, one_smul]
  rfl

/-- The chains of oriented cells are the chains of the space. -/
theorem bijective_toSpace : Function.Bijective (toSpace K : CellGroup K d α β m →ₗ[K] _) := by
  constructor
  · refine .of_comp (f := toNodal K) ?_
    rw [show toNodal K ∘ toSpace K = ofStable K d α β m from funext (toNodal_toSpace K)]
    exact (FurtherTheory.Costello.bijective_ofStable K d α β m).1
  · rw [← LinearMap.range_eq_top, eq_top_iff]
    rintro x -
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    classical
    induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem hx hy
    | of X s =>
      obtain ⟨r, rfl⟩ := (bijective_lineGenerator K (d := d) X.isSurface.toIsNodal
        (isOrder_finRange _)).2 s
      have hw := weight_mul_self X (isOrder_finRange _)
      have h := Submodule.smul_mem _
        (r * (weight d ((List.finRange _).map X.surface.get) X.lifts : K))
        (orderedChain_mem_range K X)
      rw [orderedChain, smul_smul, mul_assoc, ← Int.cast_mul, hw, Int.cast_one, mul_one,
        ← Submodule.Quotient.mk_smul, ← map_smul] at h
      convert h
      rfl

/-- The chains are the cellular chains of `G(α, β)` with coefficients in `det^d`. -/
theorem exists_cellularChains_equiv (d m : ℤ) (α β : OpenClosedBoundary L) :
    ∃ e : CellGroup K d α β m ≃ₗ[K] CellularChains K d α β m, ∀ l : SurfaceCell d α β m,
      ∃ (X : FramedCell d α β m) (s : Fibre K d X.surface), X.surface = l.1 ∧
        Submodule.span K {s} = ⊤ ∧ e (Submodule.Quotient.mk (Finsupp.single l 1)) =
          Submodule.Quotient.mk (framedChain K X s) := by
  refine ⟨.ofBijective _ (bijective_toSpace K), fun l => ?_⟩
  have hl := (standardCell l).isSurface.toIsNodal
  have hw := weight_mul_self (standardCell l) (isOrder_finRange _)
  refine ⟨standardCell l,
    (weight d ((List.finRange _).map (standardCell l).surface.get) (standardCell l).lifts : K) •
      lineGenerator K d hl (isOrder_finRange _), rfl, ?_, ?_⟩
  · refine eq_top_iff.2 fun x _ => Submodule.mem_span_singleton.2 ?_
    obtain ⟨r, rfl⟩ := (bijective_lineGenerator K (d := d) hl (isOrder_finRange _)).2 x
    refine ⟨r * (weight d ((List.finRange _).map (standardCell l).surface.get)
      (standardCell l).lifts : K), ?_⟩
    rw [smul_smul, mul_assoc, ← Int.cast_mul, hw, Int.cast_one, mul_one]
    rfl
  · refine (toSpace_single K l).trans ?_
    rw [map_smul, Submodule.Quotient.mk_smul]
    rfl

end Supplements.CellularSpace
