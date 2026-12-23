/-
The cylinder with a handle over a circle without crossings, and the maps of complexes between
states without crossings.
-/
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy
import Canon.Lemmas.Export.LinkHom.CirclesSmoothing
import Canon.Lemmas.Export.LinkHom.ColourGluing

/-!
# A handle on a circle

On one circle without crossings the product plus twice the product with a handle has the value
`3` in the colour `false` and `-1` in the colour `true`.  Any entries are those of a chain map.

## Main results

* `Export.Circles.exists_chainEntry_eq`, `Export.Circles.colourValue_handleSum`.
-/

noncomputable section

namespace Export.Circles

open BarNatan Cobordism CategoryTheory ClarkMorrisonWalker Sum Finset

/-- Without crossings there is one state. -/
instance subsingleton_state (n : ℕ) : Subsingleton (circles n).State :=
  ⟨fun _ _ => funext fun c => Fin.elim0 c⟩

/-- Between circles without crossings any entries are those of a chain map. -/
theorem exists_chainEntry_eq {R : Type} [CommRing R] {ω : Rˣ} (n : ℕ)
    (e : ∀ a a' : (circles n).State,
      stateObject R ω (circles n) a ⟶ stateObject R ω (circles n) a') :
    ∃ φ : recordComplex R ω (circles n) ⟶ recordComplex R ω (circles n),
      ∀ a a', chainEntry φ a a' = e a a' := by
  refine ⟨{ f := fun r a b => e a.1 b.1, comm' := fun i j hij => ?_ }, fun a a' => ?_⟩
  · refine funext fun a => funext fun b => absurd hij ?_
    have hi := a.2
    have hj := b.2
    rw [show b.1 = a.1 from funext fun c => Fin.elim0 c, hi] at hj
    simp only [ComplexShape.up_Rel]
    omega
  · obtain rfl : a' = a := Subsingleton.elim _ _
    exact chainEntry_eq_f (X := circles n) (Y := circles n) _
      (⟨a', rfl⟩ : (circles n).toCode.1.StateLayer (circles n).toCode.2 _) ⟨a', rfl⟩

/-- The product with a handle on every component. -/
def withHandle (O : Smoothing 0) : Cobordism O O :=
  { Cobordism.id O with genus := fun _ => 1, genus_congr := fun _ _ _ => rfl }

/-- The formal sum of the product and twice the product with handles. -/
def handleSum (O : Smoothing 0) : Cob3.freeOf O ⟶ Cob3.freeOf O :=
  𝟙 (Cob3.freeOf O) + (2 : ℤ) • Cob3.freeMk (withHandle O)

/-- A cylinder with a handle has the value of the weight `-2` of its colour. -/
theorem cobordismValue_withHandle {O : Smoothing 0} (l : O.Loop) (hl : ∀ m, m = l)
    {x : O.Loop → Bool} :
    cobordismValue x x (withHandle O) = colourPower (x l) (-2) := by
  have hcls : univ.image (withHandle O).cls =
      univ.image fun l : O.Loop =>
        ({inr (inl l), inr (inr l)} : Finset (Port O O)) :=
    image_cls_id O
  rw [cobordismValue_eq, hcls, show (withHandle O).closed = 0 from rfl, Multiset.map_zero,
    Multiset.prod_zero, mul_one]
  have hu : (univ : Finset O.Loop) = {l} :=
    eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun m _ => hl m⟩
  rw [hu, image_singleton, prod_singleton]
  have hg : ({inr (inl l), inr (inr l)} : Finset (Port O O)).sup (withHandle O).genus = 1 :=
    sup_const (insert_nonempty _ _) 1
  have hc : circleCount O O ({inr (inl l), inr (inr l)} : Finset (Port O O)) = 2 := by
    simp [circleCount, filter_or, filter_eq']
  rw [componentValue_eq (p := inr (inl l)) (b := x l) (mem_insert_self _ _) (fun q hq => ?_),
    hg, partWeight, hc]
  · congr 1
    simp [pointCount]
  · rcases mem_insert.1 hq with rfl | hq
    · rfl
    · rw [mem_singleton.1 hq]
      rfl

/-- The value of the sum: `3` in the colour `false`, `-1` in the colour `true`. -/
theorem colourValue_handleSum {O : Smoothing 0} (l : O.Loop) (hl : ∀ m, m = l)
    {x : O.Loop → Bool} (z : Cob3.freeOf O ⟶ Cob3.freeOf O)
    (hz : (Cob3l.quotient 0).map z = (Cob3l.quotient 0).map (handleSum O)) :
    colourValue x x z = bif x l then -1 else 3 := by
  rw [colourValue_congr x x hz]
  refine ((colourValueHom x x).map_add _ _).trans ?_
  rw [map_zsmul, colourValueHom_freeMk, cobordismValue_withHandle l hl]
  refine (congrArg (· + _) (colourValue_id O x)).trans ?_
  cases x l <;> decide +kernel

/-- One circle has one loop. -/
theorem loop_eq (s : (circles 1).State) (l l' : ((circles 1).smoothing s).Loop) : l = l' := by
    obtain ⟨i, rfl⟩ := exists_eq_inl 1 s l
    obtain ⟨j, rfl⟩ := exists_eq_inl 1 s l'
    rw [show i = j from Subsingleton.elim (α := Fin 1) _ _]

/-- The family of the product plus twice the product with a handle on one circle. -/
def handleFamily (a a' : (circles 1).State) :
    Cob3l.of ((circles 1).smoothing a) ⟶ Cob3l.of ((circles 1).smoothing a') :=
  eqToHom (congrArg (fun b => Cob3l.of ((circles 1).smoothing b)) (Subsingleton.elim a a')) ≫
    (Cob3l.quotient 0).map (handleSum _)

/-- Its entry at a state is the class of the sum. -/
theorem handleFamily_self (s : (circles 1).State) :
    handleFamily s s = (Cob3l.quotient 0).map (handleSum _) :=
  Category.id_comp _

end Export.Circles

end
