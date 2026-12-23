/-
The terms of the edges of the cube of a code with two strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.DeleteTwisted
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.MirrorTwisted
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.StripIndex
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.VertexCode

/-!
# The terms of an edge

Along an edge of the cube the point on one circle goes from the second arc to the first and the
points on the other circle stay on one arc.  A non-zero entry there is a count in the code without
the other arc, so it gives a twisted domain of index one without twist at the crossed pair, where
its excess is two or minus two, and with the excess of the resolution at the other one.

## Main results

* `FloerAnalysis.Gadget.exists_edgeTerm_of_false`: the other points on the second arc.
* `FloerAnalysis.Gadget.exists_edgeTerm_of_true`: the other points on the first arc.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {ι : Type*} [Fintype ι]
  {o : ι → Fin m × ZMod 4} {L k N : ι → ℕ}
  (h : ∀ i, IsStrip hc (o i) P (L i) (k i) (N i))
  (hdist : Injective fun i => circ ((o i).1, false)) (hgood : IsRigidBase edge P)
  {a b : ι → Fin m} (hab : ∀ i, a i = pt hc (o i) (k i) ∧ b i = pt hc (o i) 0)

/-- A twisted domain of index one that crosses the pair `l` and keeps the resolution `c` at the
others. -/
def IsEdgeTerm (hc : IsDartCode edge circ) (P : Finset (Fin m × ZMod 4)) (a b : ι → Fin m)
    (l : ι) (c : Bool) (x y : Finset (Fin m)) : Prop :=
  ∃ f w, IsTwisted edge P a b f x y w ∧ w l = 0 ∧ excess a b f x y l ^ 2 = 4 ∧
    (∀ j, j ≠ l → excess a b f x y j = bitSign c * w j) ∧ twistedIndex hc a b f x y w = 4

include hab

omit [Fintype ι] in
include h hdist in
/-- The pair of another strip is off a circle. -/
theorem pair_pt_ne {i j : ι} (hne : i ≠ j) (n : ℕ) :
    pt hc (o j) n ≠ a i ∧ pt hc (o j) n ≠ b i := by
  rw [(hab i).1, (hab i).2]
  exact ⟨(h j).pt_ne (h i) (hdist.ne hne.symm) _ _, (h j).pt_ne (h i) (hdist.ne hne.symm) _ _⟩

include h hdist hgood

/-- **The term of an edge whose other points lie on the second arc.** -/
theorem exists_edgeTerm_of_false [DecidableEq ι] {l l' : ι} (hne : l ≠ l')
    (hι : ∀ j, j = l ∨ j = l') {x y : Gen circ} (hx : cubePos h x l = false)
    (hy : cubePos h y l = true) (hx' : cubePos h x l' = false) (hy' : cubePos h y l' = false)
    (hxy : cubeMatrix h hdist x y ≠ 0) : IsEdgeTerm hc P a b l false x.1 y.1 := by
  classical
  obtain ⟨m₁, e, he, hr⟩ : ∃ (m₁ : ℕ) (e : Fin m₁ → Fin m),
      Injective e ∧ Set.range e = outsideArcs hc o k {l'} :=
    ⟨_, Subtype.val ∘ (Fintype.equivFin (outsideArcs hc o k {l'})).symm,
      Subtype.val_injective.comp (Equiv.injective _),
      by rw [EquivLike.range_comp, Subtype.range_coe]⟩
  have hr' : Set.range e = outsideArc hc (o l') (k l') := by rw [hr]; ext p; simp [outsideArcs]
  have hxl : ¬ InFirstArc (h l') x := by simpa [cubePos] using hx'
  have hR : MeetsCircles circ (Set.range e) := by
    rw [hr']
    refine (h l').meetsCircles x.2 (isAt_point (h l') x) ?_
    simp only [InFirstArc] at hxl
    omega
  have hkeep : ∀ z : Gen circ, cubePos h z l' = false →
      ∃ z₁, liftGen he z₁ = z := fun z hz =>
    (mem_range_liftGen_iff he h hr).2 fun j hj => by
      rw [mem_singleton.1 hj]
      simpa [cubePos] using hz
  obtain ⟨x₁, rfl⟩ := hkeep x hx'
  obtain ⟨y₁, rfl⟩ := hkeep y hy'
  obtain ⟨hgood₁, o₁, h₁, hdist₁, hpos, hcube⟩ := exists_vertexCode_false h hdist hgood
    ⟨fun _ : Fin 1 => l, fun _ _ _ => Subsingleton.elim _ _⟩
    (fun _ => by rw [mem_singleton]; exact hne)
    (fun j hj => ⟨0, ((hι j).resolve_right fun e => hj (mem_singleton.2 e)).symm⟩) he hR hr
  set hc₁ := isDartCode_deleteEdge (hc := hc) e hR he
  have hpt : ∀ i n, e (pt hc₁ (o₁ i) n) = pt hc (o l) n := fun i n =>
    congrArg Prod.fst (hpos i n)
  have hpl : ∀ z, cubePos h₁ z 0 = cubePos h (liftGen he z) l := fun z => by
    simp only [cubePos, inFirstArc_liftGen he (h l) (h₁ 0) (hpt 0)]
  rw [← hpl] at hx hy
  have hM : countMatrix hc₁ (deleteBase hc e P) x₁ y₁ ≠ 0 := by
    rw [hcube, cubeMatrix_apply] at hxy
    have e0 : changeBasisAll h₁ hdist₁ ∅ = 1 := noncommProd_empty _ _
    simpa [filter_false_of_mem, Subsingleton.elim _ (0 : Fin 1), hx, hy, e0] using hxy
  obtain ⟨G, hG⟩ : (indexOne hc₁ (deleteBase hc e P) x₁.1 y₁.1).Nonempty := by
    refine Set.nonempty_iff_ne_empty.2 fun h0 => hM ?_
    simp [countMatrix, h0]
  have hsat := (hgood.sat)
  have H : IsStripDeletion hc P (o l') (L l') (k l') (N l') a b l' (fun _ : Fin 1 => l) e
      (fun i => pt hc₁ (o₁ i) (k l)) (fun i => pt hc₁ (o₁ i) 0) :=
    { strip := h l'
      pair := hab l'
      other := fun j hj n _ => pair_pt_ne h hdist hab hj n
      injective := fun _ _ _ => Subsingleton.elim _ _
      ne := fun _ => hne
      exists_eq := fun j hj => ⟨0, ((hι j).resolve_right hj).symm⟩
      map_fst := fun i => (hab l).1.trans (hpt i _).symm
      map_snd := fun i => (hab l).2.trans (hpt i _).symm
      emb := he
      range_eq := hr'
      deletable := by
        rw [hr'] at hR ⊢
        exact (h l').isDeletable hR hsat (hgood.four hc) }
  obtain ⟨D, -, -, h1, h2, h3, h4⟩ := H.exists_squareOff
    (isTwisted_of_isDomain (a := fun i => pt hc₁ (o₁ i) (k l))
      (b := fun i => pt hc₁ (o₁ i) 0) hG.1)
  have hsq :
      excess (fun i => pt hc₁ (o₁ i) (k l)) (fun i => pt hc₁ (o₁ i) 0) G x₁.1 y₁.1 0 ^ 2 =
      4 := by
    have hp : ¬ InFirstArc (h₁ 0) x₁ := by simpa [cubePos] using hx
    have hq : InFirstArc (h₁ 0) y₁ := by simpa [cubePos] using hy
    simp only [InFirstArc] at hp
    exact (h₁ 0).excess_sq (hgood₁.isBinary (hc := hc₁)) x₁.2 y₁.2 hG ⟨rfl, rfl⟩
      (isAt_point (h₁ 0) x₁) (isAt_point (h₁ 0) y₁) (by omega) hq
  refine ⟨_, _, h1, ?_, (congrArg (· ^ 2) (h3 0)).trans hsq, fun j hj => ?_,
    h2.trans ((twistedIndex_zero hc₁ _ _).trans hG.2.2)⟩
  · rw [update_of_ne hne]
    exact (H.injective.extend_apply _ _ 0).trans rfl
  · obtain rfl := (hι j).resolve_left hj
    rw [update_self]
    exact h4 _ _ (isAt_point (h j) (liftGen he x₁)) (isAt_point (h j) (liftGen he y₁))

/-- **The term of an edge whose other points lie on the first arc.** -/
theorem exists_edgeTerm_of_true [DecidableEq ι] {l l' : ι} (hne : l ≠ l')
    (hι : ∀ j, j = l ∨ j = l') {x y : Gen circ} (hx : cubePos h x l = false)
    (hy : cubePos h y l = true) (hx' : cubePos h x l' = true) (hy' : cubePos h y l' = true)
    (hxy : cubeMatrix h hdist x y ≠ 0) : IsEdgeTerm hc P a b l true x.1 y.1 := by
  classical
  have hm := fun i => (h i).mirror hgood.sat
  have hpos : ∀ i z, cubePos hm z i = !cubePos h z i := fun i z => by
    rw [Bool.eq_not, Ne, Bool.eq_iff_iff, cubePos_eq_true_iff, cubePos_eq_true_iff,
      inFirstArc_mirror_iff (h i) hgood.sat z]
    tauto
  have hdistm : Injective fun i => circ ((mirrorDart hc (o i) (k i)).1, false) := fun i j hij => by
    refine hdist ?_
    have e := fun i => (h i).circ_pt (k i)
    exact (e i).symm.trans (hij.trans (e j))
  have habm : ∀ i, b i = pt (isDartCode_mirror hc) (mirrorDart hc (o i) (k i)) (L i - k i) ∧
      a i = pt (isDartCode_mirror hc) (mirrorDart hc (o i) (k i)) 0 := fun i => by
    refine ⟨?_, ?_⟩
    · rw [(hab i).2, ← pt_mirror_sub (h i) 0]
      rfl
    · rw [(hab i).1, pt_mirror]
      rfl
  have hT := cubeMatrix_eq_transpose h hdist hm hdistm
    (fun i => changeBasis_mirror (h i) hgood.sat) countMatrix_mirror
  obtain ⟨f, w, hf, hw, hsq, hoth, hidx⟩ := exists_edgeTerm_of_false hm hdistm
    (hgood.mirror hc) habm hne hι (x := y) (y := x)
    (by rw [hpos, hy]; rfl) (by rw [hpos, hx]; rfl) (by rw [hpos, hy']; rfl)
    (by rw [hpos, hx']; rfl) (by rw [hT, Matrix.transpose_apply]; exact hxy)
  rw [← comp_mirrorCorner_comp f] at hf hsq hoth hidx
  rw [excess_mirror] at hsq
  rw [twistedIndex_mirror hc] at hidx
  refine ⟨f ∘ mirrorCorner, w, (isTwisted_mirror hc).1 hf, hw, by rwa [neg_sq] at hsq,
    fun j hj => ?_, hidx⟩
  have e := hoth j hj
  rw [excess_mirror] at e
  simp only [bitSign] at e ⊢
  simp only [Bool.false_eq_true, if_false, if_true] at e ⊢
  linarith

end FloerAnalysis.Gadget
