import Canon.Lemmas.FactorizationHomology.CubeDeformation.Room
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Mathlib.Topology.Homotopy.Basic

/-!
# Rectilinear morphisms among all framed embeddings of cubes

On a space of morphisms between families of unions of cubes there is a homotopy from the
identity that keeps the rectilinear morphisms rectilinear and ends in them.  So the inclusion of
the space of rectilinear morphisms is a deformation retract up to homotopy.

## Main results

* `FactorizationHomology.RectFam.exists_deformation`: the homotopy.
-/

universe w

open CategoryTheory Topology Set Metric
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.CubeDeformation

variable {n : ℕ} {m m' : ℕ} {k : Fin m → ℕ} {l : Fin m' → ℕ}

/-- A slot from a union of cubes in a family of unions of cubes. -/
abbrev CubeSlot (n : ℕ) (p : ℕ) (l : Fin m' → ℕ) : Type :=
  FrFam.Slot (Sum.inl p : Piece n) (RectFam.cubesFam.{w} l)

/-- The morphisms between two families of unions of cubes. -/
abbrev CubeHom (n : ℕ) (k : Fin m → ℕ) (l : Fin m' → ℕ) : Type :=
  (RectFam.cubesFam.{w} (n := n) k) ⟶ RectFam.cubesFam l

/-- The cube in which a slot puts the centre of the cube `c`, if it does. -/
def slotLabel {p : ℕ} (c : Fin p) : CubeSlot.{w} n p l → Option (Σ j, Fin (l j)) :=
  Sum.elim (fun _ => none) fun s => some ⟨s.1, target s.2 c⟩

/-- The centre of the cube `c` in a slot, or zero. -/
def slotCentre {p : ℕ} (c : Fin p) : CubeSlot.{w} n p l → Fin n → ℝ :=
  Sum.elim (fun _ => 0) fun s => centre s.2 c

/-- The cubes into which a morphism sends the cubes. -/
def label (f : CubeHom.{w} n k l) (u : Σ i, Fin (k i)) : Option (Σ j, Fin (l j)) :=
  slotLabel u.2 (f.1 u.1)

/-- The centres of the cubes of a morphism. -/
def homCentre (f : CubeHom.{w} n k l) (u : Σ i, Fin (k i)) : Fin n → ℝ :=
  slotCentre u.2 (f.1 u.1)

/-- The slots depend continuously on the morphism. -/
theorem continuous_homSlot (i : Fin m) : Continuous fun f : CubeHom.{w} n k l => f.1 i :=
  (continuous_apply i).comp continuous_subtype_val

/-- The labels of a morphism are locally constant. -/
theorem isLocallyConstant_label :
    IsLocallyConstant fun f : CubeHom.{w} n k l => label f := by
  let _ : TopologicalSpace (Option (Σ j, Fin (l j))) := ⊥
  have : DiscreteTopology (Option (Σ j, Fin (l j))) := ⟨rfl⟩
  refine (IsLocallyConstant.iff_continuous _).2 (continuous_pi fun u => ?_)
  have h : Continuous (slotLabel (n := n) (l := l) u.2) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun j =>
      (continuous_of_discreteTopology (f := fun t : Fin (l j) =>
        (some ⟨j, t⟩ : Option (Σ j, Fin (l j))))).comp (continuous_target u.2)⟩
  exact h.comp (continuous_homSlot u.1)

/-- The centres of a morphism are continuous. -/
theorem continuous_homCentre (u : Σ i, Fin (k i)) :
    Continuous fun f : CubeHom.{w} n k l => homCentre f u :=
  (show Continuous (slotCentre (n := n) (l := l) u.2) from
    continuous_sum_dom.2 ⟨continuous_const,
      continuous_sigma fun _ => continuous_centre u.2⟩).comp (continuous_homSlot u.1)

/-- The room around a centre of a morphism, or one for a cube sent to the base point. -/
def homRoom (f : CubeHom.{w} n k l) (u : Σ i, Fin (k i)) : ℝ :=
  if label f u = none then 1 else room (label f) (homCentre f) u

/-- The room in a morphism is positive. -/
theorem homRoom_pos (f : CubeHom.{w} n k l) (u : Σ i, Fin (k i)) : 0 < homRoom f u := by
  unfold homRoom
  split_ifs with h
  · exact one_pos
  obtain ⟨i, c⟩ := u
  rcases hs : f.1 i with t | ⟨j, e⟩
  · exact absurd (by simp [label, slotLabel, hs]) h
  refine room_pos (by simpa [homCentre, slotCentre, hs] using norm_centre_lt e c) ?_
  rintro ⟨i', c'⟩ hne hlab hcen
  rcases hs' : f.1 i' with t' | ⟨j', e'⟩
  · simp [label, slotLabel, hs, hs'] at hlab
  have hlab' : (⟨j', target e' c'⟩ : Σ j, Fin (l j)) = ⟨j, target e c⟩ := by
    simpa [label, slotLabel, hs, hs'] using hlab
  obtain ⟨rfl, ht⟩ := Sigma.mk.inj hlab'
  have hcen' : centre e' c' = centre e c := by simpa [homCentre, slotCentre, hs, hs'] using hcen
  by_cases hi : i' = i
  · subst hi
    obtain rfl : e' = e := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hs'.symm.trans hs))).2
    exact centre_ne e' (fun h => hne (by rw [h])) (eq_of_heq ht) hcen'
  · exact Set.disjoint_left.1 (f.2 i' i j' e' e hi hs' hs) ⟨(c', origin), rfl⟩
      ⟨(c, origin), Prod.ext (eq_of_heq ht).symm (Subtype.ext hcen'.symm)⟩

/-- The room in a morphism is continuous. -/
theorem continuous_homRoom (u : Σ i, Fin (k i)) :
    Continuous fun f : CubeHom.{w} n k l => homRoom f u := by
  refine continuous_iff_continuousAt.2 fun f₀ => ?_
  have h : Continuous fun f : CubeHom.{w} n k l =>
      if label f₀ u = none then (1 : ℝ) else room (label f) (homCentre f) u := by
    split_ifs
    · exact continuous_const
    · exact continuous_room isLocallyConstant_label continuous_homCentre u
  refine h.continuousAt.congr ?_
  filter_upwards [isLocallyConstant_label.eventually_eq f₀] with f hf
  rw [homRoom, hf]

/-- The bounds for the radii of the cubes of the member `i`. -/
def homBound (f : CubeHom.{w} n k l) (i : Fin m) (c : Fin (k i)) : Ioi (0 : ℝ) :=
  ⟨homRoom f ⟨i, c⟩, homRoom_pos f ⟨i, c⟩⟩

/-- A change of the embeddings of cubes with small radii, in every pair of numbers of cubes. -/
abbrev Change (n : ℕ) : Type := ∀ {p p' : ℕ}, Small n p p' → CubeEmb n p p'

/-- A slot changed. -/
def changeSlot (D : Change n) {p : ℕ} (s : Fin p → Ioi (0 : ℝ)) :
    CubeSlot.{w} n p l → CubeSlot.{w} n p l :=
  Sum.map id fun t => ⟨t.1, D (toSmall (s, t.2))⟩

/-- The image of a changed slot in a cube lies near a centre of that cube or in the old image. -/
theorem changeSlot_eq_inr {D : Change n} {p : ℕ} {s : Fin p → Ioi (0 : ℝ)}
    {t : CubeSlot.{w} n p l} {j : Fin m'} {e' : CubeEmb n p (l j)}
    (h : changeSlot D s t = Sum.inr ⟨j, e'⟩) :
    ∃ e, t = Sum.inr ⟨j, e⟩ ∧ e' = D (toSmall (s, e)) := by
  rcases t with t | ⟨j', e⟩
  · exact absurd h Sum.inl_ne_inr
  · obtain ⟨rfl, he⟩ := Sigma.mk.inj (Sum.inr.inj h)
    exact ⟨e, rfl, (eq_of_heq he).symm⟩

/-- The shrinking at one time as a change. -/
def shrinkChange (n : ℕ) (τ : I) : Change n := fun q => shrunk q τ

/-- The linearisation at one stage as a change. -/
def linChange (n : ℕ) (p : Stage) : Change n := fun q => linearised q p

/-- The members of a shrunk morphism have disjoint images. -/
theorem isDisjoint_shrinkChange (τ : I) (f : CubeHom.{w} n k l) :
    FrFam.Slot.IsDisjoint (X := RectFam.cubesFam.{w} k) (Y := RectFam.cubesFam.{w} l)
      fun i => changeSlot (shrinkChange n τ) (homBound f i) (f.1 i) := by
  intro i i' j e e' hii' h h'
  obtain ⟨e₀, h₀, rfl⟩ := changeSlot_eq_inr h
  obtain ⟨e₀', h₀', rfl⟩ := changeSlot_eq_inr h'
  exact (f.2 i i' j e₀ e₀' hii' h₀ h₀').mono (range_shrunk_subset _ τ) (range_shrunk_subset _ τ)

/-- In a morphism the room and the centre of a cube that is embedded. -/
theorem homRoom_eq {f : CubeHom.{w} n k l} {i : Fin m} {j : Fin m'} {e : CubeEmb n (k i) (l j)}
    (h : f.1 i = Sum.inr ⟨j, e⟩) (c : Fin (k i)) :
    homRoom f ⟨i, c⟩ = room (label f) (homCentre f) ⟨i, c⟩ ∧ homCentre f ⟨i, c⟩ = centre e c :=
  ⟨if_neg (by simp [label, slotLabel, h]), by simp [homCentre, slotCentre, h]⟩

/-- The members of a linearised morphism have disjoint images. -/
theorem isDisjoint_linChange (p : Stage) (f : CubeHom.{w} n k l) :
    FrFam.Slot.IsDisjoint (X := RectFam.cubesFam.{w} k) (Y := RectFam.cubesFam.{w} l)
      fun i => changeSlot (linChange n p) (homBound f i) (f.1 i) := by
  intro i i' j e e' hii' h h'
  obtain ⟨e₀, h₀, rfl⟩ := changeSlot_eq_inr h
  obtain ⟨e₀', h₀', rfl⟩ := changeSlot_eq_inr h'
  refine Set.disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨c, hc, hdc⟩ := mem_range_linearised hz
  obtain ⟨c', hc', hdc'⟩ := mem_range_linearised hz'
  have hlab : label f ⟨i', c'⟩ = label f ⟨i, c⟩ := by
    simp only [label, h₀, h₀', slotLabel, Sum.elim_inr]
    exact congrArg (fun t => some (⟨j, t⟩ : Σ j, Fin (l j))) (hc'.symm.trans hc)
  have hne : (⟨i', c'⟩ : Σ i, Fin (k i)) ≠ ⟨i, c⟩ := fun h => hii' (congrArg Sigma.fst h).symm
  have h1 := room_add_room_le (label f) (homCentre f) hne hlab
  rw [(homRoom_eq h₀ c).2, (homRoom_eq h₀' c').2] at h1
  have hb : reach e₀ (toSmall (homBound f i, e₀)).1.2 c ≤ homRoom f ⟨i, c⟩ / 2 :=
    reach_toSmall_le (homBound f i, e₀) c
  have hb' : reach e₀' (toSmall (homBound f i', e₀')).1.2 c' ≤ homRoom f ⟨i', c'⟩ / 2 :=
    reach_toSmall_le (homBound f i', e₀') c'
  change dist z.2.1 (centre e₀ c) < reach e₀ (toSmall (homBound f i, e₀)).1.2 c at hdc
  change dist z.2.1 (centre e₀' c') < reach e₀' (toSmall (homBound f i', e₀')).1.2 c' at hdc'
  have h2 := dist_triangle_left (centre e₀ c) (centre e₀' c') z.2.1
  have hp := homRoom_pos f ⟨i, c⟩
  have hp' := homRoom_pos f ⟨i', c'⟩
  rw [(homRoom_eq h₀ c).1] at hb hp
  rw [(homRoom_eq h₀' c').1] at hb' hp'
  linarith

/-- A morphism changed by the shrinking. -/
def shrunkHom (f : CubeHom.{w} n k l) (τ : I) : CubeHom.{w} n k l :=
  ⟨fun i => changeSlot (shrinkChange n τ) (homBound f i) (f.1 i), isDisjoint_shrinkChange τ f⟩

/-- A morphism changed by the linearisation. -/
def linearisedHom (f : CubeHom.{w} n k l) (p : Stage) : CubeHom.{w} n k l :=
  ⟨fun i => changeSlot (linChange n p) (homBound f i) (f.1 i), isDisjoint_linChange p f⟩

/-- Changing the slots is continuous where the change is. -/
theorem continuous_changeSlot {T : Type*} [TopologicalSpace T] (D : T → Change n)
    (hD : ∀ {p p' : ℕ}, Continuous fun q : Small n p p' × T => D q.2 q.1) {p : ℕ} :
    Continuous fun q : ((Fin p → Ioi (0 : ℝ)) × T) × CubeSlot.{w} n p l =>
      changeSlot (D q.1.2) q.1.1 q.2 := by
  refine ProdSumDom.continuous_prod_sum (continuous_inl.comp continuous_snd)
    (ProdSumDom.continuous_prod_sigma fun j => ?_)
  exact continuous_inr.comp (continuous_sigmaMk.comp (hD.comp ((continuous_toSmall.comp
    ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_snd.comp continuous_fst))))

/-- The bounds for the radii are continuous. -/
theorem continuous_homBound (i : Fin m) : Continuous fun f : CubeHom.{w} n k l => homBound f i :=
  continuous_pi fun c => Continuous.subtype_mk (continuous_homRoom ⟨i, c⟩) _

/-- The shrinking of morphisms is continuous. -/
theorem continuous_shrunkHom :
    Continuous fun q : I × CubeHom.{w} n k l => shrunkHom q.2 q.1 :=
  Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_changeSlot (shrinkChange n) continuous_shrunk).comp
      ((((continuous_homBound i).comp continuous_snd).prodMk continuous_fst).prodMk
        ((continuous_homSlot i).comp continuous_snd))) _

/-- The linearisation of morphisms is continuous. -/
theorem continuous_linearisedHom :
    Continuous fun q : Stage × CubeHom.{w} n k l => linearisedHom q.2 q.1 :=
  Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_changeSlot (linChange n) continuous_linearised).comp
      ((((continuous_homBound i).comp continuous_snd).prodMk continuous_fst).prodMk
        ((continuous_homSlot i).comp continuous_snd))) _

/-- At the time zero nothing has shrunk. -/
theorem shrunkHom_zero (f : CubeHom.{w} n k l) : shrunkHom f 0 = f := by
  refine Subtype.ext (funext fun i => ?_)
  change changeSlot (shrinkChange n 0) (homBound f i) (f.1 i) = f.1 i
  rcases f.1 i with t | ⟨j, e⟩
  · rfl
  · exact congrArg Sum.inr (congrArg (Sigma.mk j) (shrunk_zero _))

/-- The linearisation starts where the shrinking ends. -/
theorem shrunkHom_one (f : CubeHom.{w} n k l) :
    shrunkHom f 1 = linearisedHom f ⟨(1, 1), Or.inl rfl⟩ := by
  refine Subtype.ext (funext fun i => ?_)
  change changeSlot (shrinkChange n 1) (homBound f i) (f.1 i) =
    changeSlot (linChange n ⟨(1, 1), Or.inl rfl⟩) (homBound f i) (f.1 i)
  rcases f.1 i with t | ⟨j, e⟩
  · rfl
  · exact congrArg Sum.inr (congrArg (Sigma.mk j) (shrunk_one _))

/-- Shrinking keeps rectilinear morphisms rectilinear. -/
theorem isRectilinear_shrunkHom {f : CubeHom.{w} n k l} (hf : FrFam.Hom.IsRectilinear f) (τ : I) :
    FrFam.Hom.IsRectilinear (shrunkHom f τ) := fun i => by
  have hi := hf i
  change (changeSlot (shrinkChange n τ) (homBound f i) (f.1 i)).IsRect
  rcases hs : f.1 i with t | ⟨j, e⟩
  · trivial
  · rw [hs] at hi
    exact isRect_shrunk (q := toSmall (homBound f i, e)) hi τ

/-- Linearising keeps rectilinear morphisms rectilinear. -/
theorem isRectilinear_linearisedHom {f : CubeHom.{w} n k l} (hf : FrFam.Hom.IsRectilinear f)
    (p : Stage) : FrFam.Hom.IsRectilinear (linearisedHom f p) := fun i => by
  have hi := hf i
  change (changeSlot (linChange n p) (homBound f i) (f.1 i)).IsRect
  rcases hs : f.1 i with t | ⟨j, e⟩
  · trivial
  · rw [hs] at hi
    exact isRect_linearised (q := toSmall (homBound f i, e)) hi p

/-- At the last stage every morphism is rectilinear. -/
theorem isRectilinear_linearisedHom_of_eq_zero (f : CubeHom.{w} n k l) {p : Stage}
    (hp : p.1.2 = 0) : FrFam.Hom.IsRectilinear (linearisedHom f p) := fun i => by
  change (changeSlot (linChange n p) (homBound f i) (f.1 i)).IsRect
  rcases hs : f.1 i with t | ⟨j, e⟩
  · trivial
  · exact isRect_linearised_of_eq_zero (toSmall (homBound f i, e)) hp

/-- The stage at a time: first to the centre, then back along the paths. -/
def stageAt (τ : I) : Stage :=
  ⟨(Set.projIcc 0 1 zero_le_one (1 - 2 * (τ : ℝ)), Set.projIcc 0 1 zero_le_one (2 - 2 * (τ : ℝ))),
    (le_total (τ : ℝ) (1 / 2)).imp
      (fun h => Set.projIcc_of_right_le zero_le_one
        (show (1 : ℝ) ≤ 2 - 2 * (τ : ℝ) by linarith))
      (fun h => Set.projIcc_of_le_left zero_le_one
        (show 1 - 2 * (τ : ℝ) ≤ 0 by linarith))⟩

/-- The stages are continuous in the time. -/
theorem continuous_stageAt : Continuous stageAt :=
  Continuous.subtype_mk ((continuous_projIcc.comp
      (show Continuous fun τ : I => 1 - 2 * (τ : ℝ) by fun_prop)).prodMk
    (continuous_projIcc.comp (show Continuous fun τ : I => 2 - 2 * (τ : ℝ) by fun_prop))) _

/-- The first stage. -/
theorem stageAt_zero : stageAt 0 = ⟨(1, 1), Or.inl rfl⟩ := by
  refine Subtype.ext (Prod.ext ?_ ?_) <;>
    exact Set.projIcc_of_right_le zero_le_one (by rw [Set.Icc.coe_zero]; norm_num)

/-- At the last stage the time of the matrices is zero. -/
theorem stageAt_one : (stageAt 1).1.2 = 0 :=
  Set.projIcc_of_le_left zero_le_one (show 2 - 2 * ((1 : I) : ℝ) ≤ 0 by simp)

section Deformation


/-- A shrinking followed by a linearisation gives a deformation: the maps are general here, so
that elaboration does not unfold those of the cubes. -/
private theorem exists_deformation_of {X : Type*} [TopologicalSpace X] (P : X → Prop)
    (S : X → I → X) (L : X → Stage → X) (hS : Continuous fun q : I × X => S q.2 q.1)
    (hL : Continuous fun q : Stage × X => L q.2 q.1) (h0 : ∀ f, S f 0 = f)
    (h1 : ∀ f, S f 1 = L f (stageAt 0)) (hend : ∀ f, P (L f (stageAt 1)))
    (hSP : ∀ {f}, P f → ∀ τ, P (S f τ)) (hLP : ∀ {f}, P f → ∀ p, P (L f p)) :
    ∃ (g : C(X, X)) (H : ContinuousMap.Homotopy (ContinuousMap.id X) g),
      (∀ f, P (g f)) ∧ ∀ t f, P f → P (H (t, f)) := by
  let h : C(X, X) := ⟨fun q => S q 1, hS.comp (Continuous.prodMk_right (1 : I))⟩
  let g : C(X, X) := ⟨fun q => L q (stageAt 1), hL.comp (Continuous.prodMk_right (stageAt 1))⟩
  let A : ContinuousMap.Homotopy (ContinuousMap.id X) h :=
    { toFun := fun q => S q.2 q.1
      continuous_toFun := hS
      map_zero_left := h0
      map_one_left := fun _ => rfl }
  let B : ContinuousMap.Homotopy h g :=
    { toFun := fun q => L q.2 (stageAt q.1)
      continuous_toFun := hL.comp
        ((continuous_stageAt.comp continuous_fst).prodMk continuous_snd)
      map_zero_left := fun f => (h1 f).symm
      map_one_left := fun _ => rfl }
  refine ⟨g, A.trans B, hend, fun t f hf => ?_⟩
  rw [ContinuousMap.Homotopy.trans_apply]
  split_ifs
  · exact hSP hf _
  · exact hLP hf _

/-- The deformation of the morphisms between two families of unions of cubes. -/
theorem exists_deformation_cubes : ∃ (g : C(CubeHom.{w} n k l, CubeHom.{w} n k l))
    (H : ContinuousMap.Homotopy (ContinuousMap.id (CubeHom.{w} n k l)) g),
      (∀ f, FrFam.Hom.IsRectilinear (g f)) ∧
        ∀ t f, FrFam.Hom.IsRectilinear f → FrFam.Hom.IsRectilinear (H (t, f)) :=
  exists_deformation_of (X := CubeHom.{w} n k l) FrFam.Hom.IsRectilinear shrunkHom linearisedHom
    continuous_shrunkHom continuous_linearisedHom shrunkHom_zero
    (fun f => by rw [stageAt_zero]; exact shrunkHom_one f)
    (fun f => isRectilinear_linearisedHom_of_eq_zero f stageAt_one) isRectilinear_shrunkHom
    isRectilinear_linearisedHom

end Deformation

end FactorizationHomology.CubeDeformation

namespace FactorizationHomology.RectFam

open CubeDeformation

variable {n : ℕ}

/-- **Deformation to rectilinear morphisms.**  Between two families of unions of cubes the space
of all morphisms has a homotopy from the identity to a map with rectilinear values, during which
the rectilinear morphisms stay rectilinear. -/
theorem exists_deformation (a b : RectFam.{w} n) : ∃ (g : C(a.1 ⟶ b.1, a.1 ⟶ b.1))
    (H : ContinuousMap.Homotopy (ContinuousMap.id (a.1 ⟶ b.1)) g),
      (∀ f, FrFam.Hom.IsRectilinear (g f)) ∧
        ∀ t f, FrFam.Hom.IsRectilinear f → FrFam.Hom.IsRectilinear (H (t, f)) := by
  obtain ⟨m, k, rfl⟩ := exists_eq_cubes a
  obtain ⟨m', l, rfl⟩ := exists_eq_cubes b
  exact exists_deformation_cubes

end FactorizationHomology.RectFam

end
