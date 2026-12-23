/-
Symmetries of a decorated sphere carry strands along pieces of wall to such strands.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.Loops.PieceWays
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.RadialChart
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.EndTurns
import Canon.Lemmas.DefectTQFT.RTDefect.Shell.Proofs.TurnedRows
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Halves
import Canon.Lemmas.FurtherNotions.RTDefect.LabelStrands

/-!
# Symmetries and the strands along pieces of wall

The cylinder over a decorated sphere adds a strand along every piece of wall to a state.  The
mapping cylinder of a symmetry of the sphere turns the punctures and moves them by a braid.  The
strands along the pieces of wall go with them, and become those of the pieces to which the symmetry
carries the given ones.

## Main results

* `DefectTQFT.RTDefect.equatorEquiv_cylinderMap`: mapping cylinders on the equator.
* `DefectTQFT.RTDefect.IsSymmetry.exists_isPieceStrand`: mapping cylinders and pieces of wall.
-/

open CategoryTheory MonoidalCategory TensorCat FurtherNotions.RTDefect
open Braid (BraidGroup)
open Published3.closedBraidLongitude (exponent)

noncomputable section

universe v u

namespace DefectTQFT.RTDefect

open MappingCylinder

section Numbers

/-- Full turns at a puncture change the ways to its walls. -/
theorem way_add_mul {marks : Bool → List ℕ} (around : ∀ b, Fin (marks b).length → List ℕ)
    (back : ∀ b, Fin (marks b).length → ℕ) {q : Puncture marks}
    (h : (around q.1 q.2).length ≠ 0) (m c : ℤ) :
    way around back q (m + c * (around q.1 q.2).length) =
      way around back q m * FreeGroup.of (place q) ^ (if q.1 then -c else c) := by
  have hT : ((around q.1 q.2).length : ℤ) ≠ 0 := by exact_mod_cast h
  simp only [way, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ hT]
  rw [mul_assoc, ← zpow_add]
  congr 2
  split_ifs <;> ring

/-- The order of two walls at a puncture before and after a turn past `c` and `c'` times all
walls. -/
private theorem ite_lt_turned {T m n m₀ n₀ r c c' : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (hm₀ : 0 ≤ m₀)
    (hn₀ : 0 ≤ n₀) (hm' : m < T) (hn' : n < T) (hm₀' : m₀ < T) (hn₀' : n₀ < T)
    (hc : m₀ + r = m + c * T) (hc' : n₀ + r = n + c' * T) :
    (if m₀ < n₀ then (1 : ℤ) else 0) = (if m < n then 1 else 0) + (c' - c) ∧
      (if n₀ < m₀ then (1 : ℤ) else 0) = (if n < m then 1 else 0) - (c' - c) := by
  have he : (c' - c) * T = (n₀ - m₀) - (n - m) := by linarith
  have h₁ : c' - c < 2 := by nlinarith
  have h₂ : -2 < c' - c := by nlinarith
  obtain h | h | h : c' - c = -1 ∨ c' - c = 0 ∨ c' - c = 1 := by omega
  all_goals rw [h] at he ⊢; constructor <;> split_ifs <;> omega

end Numbers

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back}
  [LeftRigidCategory (regionProduct E d.regions).carrier]

/-- The mapping cylinder of a symmetry on the equator: turns of the strands and a braid. -/
theorem equatorEquiv_cylinderMap {ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj}
    {T : ∀ i, endRow d i ⟶ endRow d i}
    (hT : ∀ q, T (place q) = eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)) ≫
      bentTurn StrandLabel.obj (q.1, d.strand q.1 q.2) (ρ q.1 q.2) ≫
        eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)).symm)
    {β : BraidGroup (size d.marks)} (hβ : ∀ i, ends d (BraidGroup.toPerm _ β i) = ends d i)
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    equatorEquiv d (cylinderMap hβ ρ f) = equatorEquiv d f ≫ rowHom T ≫
      Anyon.braidMor β (endRow d) (endRow d) fun i => congrArg (endObj StrandLabel.obj) (hβ i) := by
  have h := bendEquiv_comp StrandLabel.obj rfl (d.strand false) (fun i => (true, d.strand true i))
    (fun i => (ρ false i).inv) (fun i => (ρ true i).hom) T (fun i j hj e => ?_)
    (fun i j hj e => ?_) f
  · have key {X Y : (regionProduct E d.regions).carrier} {f f' : 𝟙_ _ ⟶ X} {T : X ⟶ X}
        (h : f' = f ≫ T) (p : X = Y) :
        f' ≫ eqToHom p = (f ≫ eqToHom p) ≫ eqToHom p.symm ≫ T ≫ eqToHom p := by
      subst p
      simp [h]
    rw [cylinderMap, Equiv.apply_symm_apply]
    exact (congrArg (· ≫ _) (key h (orderedTensor_eq_chargeObj _))).trans (Category.assoc _ _ _)
  · obtain rfl : j = place ⟨true, i⟩ := Fin.ext hj
    exact hT ⟨true, i⟩
  · obtain rfl : j = place ⟨false, i⟩ := Fin.ext (by simp [place]; omega)
    exact hT ⟨false, i⟩

/-- A symmetry carries the puncture `q₀` to `q` and turns it there, so that the wall `m` comes from
the wall `m₀`.  The turn `T` on the equator carries the action of the wall before to that after it,
up to full turns. -/
private theorem exists_turnedEnd (hθ : IsRibbon (regionProduct E d.regions).twist)
    {q₀ q : Puncture d.marks} (hq : (q.1, d.strand q.1 q.2) = (q₀.1, d.strand q₀.1 q₀.2)) {r : ℤ}
    {ρ : (d.strand q₀.1 q₀.2).obj ≅ (d.strand q₀.1 q₀.2).obj}
    (hρ : (d.strand q₀.1 q₀.2).IsTurn r ρ) {m₀ m : ℕ} {c : ℤ}
    (hm₀ : m₀ < (d.strand q₀.1 q₀.2).walls.length)
    (hm : (m₀ : ℤ) + r = m + c * (d.strand q₀.1 q₀.2).walls.length) {w : WallAmong P d.regions}
    {s : ℤˣ} {b : (w.mon E).X ⊗ (d.strand q.1 q.2).obj ⟶ (d.strand q.1 q.2).obj}
    (hb : (d.strand q.1 q.2).actions[m]? = some ⟨w, s, b⟩)
    {T : endRow d (place q₀) ⟶ endRow d (place q₀)}
    (hT : T = eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q₀)) ≫
      bentTurn StrandLabel.obj (q₀.1, d.strand q₀.1 q₀.2) ρ ≫
        eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q₀)).symm) :
    ∃ (a : (w.mon E).X ⊗ (d.strand q₀.1 q₀.2).obj ⟶ (d.strand q₀.1 q₀.2).obj)
      (γ δ : ∀ X : (regionProduct E d.regions).carrier, (w.mon E).X ⊗ X ⟶ X),
      (d.strand q₀.1 q₀.2).actions[m₀]? = some ⟨w, s, a⟩ ∧
        γ (endRow d (place q₀)) = endAct d true s q₀ a ∧
        δ (endRow d (place q)) = endAct d true s q b ∧
        γ (endRow d (place q₀)) ≫ T = (w.mon E).X ◁ T ≫
          turnAround (regionProduct E d.regions).twist (if q₀.1 then c else -c) _ _ ≫
            δ (endRow d (place q₀)) := by
  let τ := (regionProduct E d.regions).twist
  let X₀ := d.strand q₀.1 q₀.2
  have hcast : ∀ (e : Bool × StrandLabel P E d.regions) (_ : e = (q₀.1, X₀))
      (b : (w.mon E).X ⊗ e.2.obj ⟶ e.2.obj) (_ : e.2.actions[m]? = some ⟨w, s, b⟩),
      ∃ b₀, X₀.actions[m]? = some ⟨w, s, b₀⟩ ∧ ∀ (Z : (regionProduct E d.regions).carrier)
        (h : endObj StrandLabel.obj e = Z) (h' : endObj StrandLabel.obj (q₀.1, X₀) = Z),
          conjAct (eqToIso h') (bentAct StrandLabel.obj τ true s (q₀.1, X₀) b₀) =
            conjAct (eqToIso h) (bentAct StrandLabel.obj τ true s e b) := by
    rintro _ rfl b hb
    exact ⟨b, hb, fun _ _ _ => rfl⟩
  obtain ⟨b₀, hb₀, hδ⟩ := hcast _ hq b hb
  obtain ⟨a, ha⟩ := hρ.exists_action hm₀ hm hb₀
  have hfam {A Y : (regionProduct E d.regions).carrier} (f : A ⊗ Y ⟶ Y) :
      ∃ γ : ∀ X, A ⊗ X ⟶ X, ∀ (X) (h : Y = X), γ X = conjAct (eqToIso h) f := by
    classical
    exact ⟨fun X => if h : Y = X then conjAct (eqToIso h) f else 0, fun X h => dif_pos h⟩
  obtain ⟨γ, hγ⟩ := hfam (bentAct StrandLabel.obj τ true s (q₀.1, X₀) a)
  obtain ⟨δ, hδ'⟩ := hfam (bentAct StrandLabel.obj τ true s (q₀.1, X₀) b₀)
  have h₀ := congrArg (endObj StrandLabel.obj) (ends_place q₀).symm
  refine ⟨a, γ, δ, ha, hγ _ h₀, ?_, ?_⟩
  · have h₁ := congrArg (endObj StrandLabel.obj) (ends_place q).symm
    exact (hδ' _ ((congrArg (endObj StrandLabel.obj) hq.symm).trans h₁)).trans (hδ _ h₁ _)
  · have key {A Y V : (regionProduct E d.regions).carrier} (h : Y = V) {f g : A ⊗ Y ⟶ Y}
        {B : Y ⟶ Y} {c : ℤ} (e : f ≫ B = A ◁ B ≫ turnAround τ c A Y ≫ g) :
        conjAct (eqToIso h) f ≫ eqToHom h.symm ≫ B ≫ eqToHom h =
          A ◁ (eqToHom h.symm ≫ B ≫ eqToHom h) ≫ turnAround τ c A V ≫ conjAct (eqToIso h) g := by
      subst h
      simpa [conjAct] using e
    rw [hγ _ h₀, hδ' _ h₀, hT]
    exact key h₀ (hρ.bentAct_comp_bentTurn_mul hθ hm ha hb₀ true q₀.1 s)

attribute [local instance] FrobeniusObj.map Functor.obj.instComonObj wallFrobenius

section Piece

variable {q q' : Puncture d.marks} {l : List ℕ} {m n u t : ℕ} {w : WallAmong P d.regions} {s : ℤˣ}
  {a : (w.mon E).X ⊗ (d.strand q.1 q.2).obj ⟶ (d.strand q.1 q.2).obj}
  {a' : (w.mon E).X ⊗ (d.strand q'.1 q'.2).obj ⟶ (d.strand q'.1 q'.2).obj}

open MonObj ComonObj

/-- The strand along a piece of wall on the equator. -/
private theorem equatorEquiv_piece (hθ : IsRibbon (regionProduct E d.regions).twist)
    (hm : (d.around q.1 q.2)[m]? = some u) (hn : (d.around q'.1 q'.2)[n]? = some t)
    (ha : (d.strand q.1 q.2).actions[m]? = some ⟨w, if q.1 then -1 else 1, a⟩)
    (ha' : (d.strand q'.1 q'.2).actions[n]? = some ⟨w, s, a'⟩)
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hi : [(d.marks q.1)[q.2], u] <+: l)
    (hj : [(d.marks q'.1)[q'.2], t] <+: l.reverse)
    {φ φ' : ∀ X : (regionProduct E d.regions).carrier, (w.mon E).X ⊗ X ⟶ X}
    (hφ : φ (endRow d (place q)) = endAct d true (if q.1 then -1 else 1) q a)
    (hφ' : φ' (endRow d (place q')) = endAct d true s q' a')
    (f : (orderedTensor fun i => (d.strand false i).obj) ⟶
      orderedTensor fun i => (d.strand true i).obj) :
    equatorEquiv d (alongWall (X := fun b i => (d.strand b i).obj)
      (regionProduct E d.regions).twist (η ≫ Δ[(w.mon E).X])
        (h.toEquatorialSphere.back q.1 q.2) m n q.1 q'.1 q.2 q'.2 a a' f) =
      equatorEquiv d f ≫ alongWay (regionProduct E d.regions).twist (η ≫ Δ[(w.mon E).X]) φ φ'
        (List.ofFn (endRow d)) (place q) (place q')
        ((way d.around back q m)⁻¹ * way d.around back q' n)
        ((exponent (place q) ((way d.around back q m)⁻¹ * way d.around back q' n)).toAdd +
          (exponent (place q') ((way d.around back q m)⁻¹ * way d.around back q' n)).toAdd +
            pieceTurn q q' m n) := by
  let d' := h.toEquatorialSphere
  have hb {q : Puncture d.marks} {m u : ℕ} (hm : (d.around q.1 q.2)[m]? = some u) :
      decide (m < d'.back q.1 q.2) = decide (m < back q.1 q.2) := by
    simp [d', EquatorialSphere.back, (List.getElem?_eq_some_iff.1 hm).1]
  have h₁ := mem_ends_iff_getElem? (d := d').2 ⟨m, hm, ha, rfl⟩
  have h₂ := mem_ends_iff_getElem? (d := d').2 ⟨n, hn, ha', rfl⟩
  have h₃ := behind_eq_of_isPiece d' hl hi hj (List.of_mem_zip h₁).1 (List.of_mem_zip h₂).1
  have hs : s = if q'.1 then 1 else -1 := by
    rw [← h₃] at h₂
    exact sign_of_isPiece h₁ h₂ rfl hl hi hj
  have hmn : q = q' → m ≠ n := by
    rintro rfl rfl
    obtain rfl := Option.some.inj (hm.symm.trans hn)
    exact iff_not_self (isInward_of_isPiece d' hl hi hj)
  refine Eq.trans ?_ (equatorEquiv_alongWall_goAlong (back := back) hθ hmn rfl hs ha ha'
    (List.getElem?_eq_some_iff.1 hm).1 (List.getElem?_eq_some_iff.1 hn).1
    (decide_eq_decide.1 ((hb hm).symm.trans (h₃.trans (hb hn)))) hφ hφ' _ f)
  have key (x y : ℕ) (h : decide (m < x) = decide (m < y)) :
      alongWall (X := fun b i => (d.strand b i).obj) (regionProduct E d.regions).twist
        (η ≫ Δ[(w.mon E).X]) x m n q.1 q'.1 q.2 q'.2 a a' f =
      alongWall (X := fun b i => (d.strand b i).obj) (regionProduct E d.regions).twist
        (η ≫ Δ[(w.mon E).X]) y m n q.1 q'.1 q.2 q'.2 a a' f := by
    simp only [alongWall, h]
  exact congrArg (equatorEquiv d) (key _ _ (hb hm))

omit [LeftRigidCategory (regionProduct E d.regions).carrier] in
/-- The strand along a piece of wall is a linear map of the states. -/
private theorem exists_pieceStrand (hm : (d.around q.1 q.2)[m]? = some u)
    (hn : (d.around q'.1 q'.2)[n]? = some t)
    (ha : (d.strand q.1 q.2).actions[m]? = some ⟨w, if q.1 then -1 else 1, a⟩)
    (ha' : (d.strand q'.1 q'.2).actions[n]? = some ⟨w, s, a'⟩)
    (hl : IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l) (hi : [(d.marks q.1)[q.2], u] <+: l)
    (hj : [(d.marks q'.1)[q'.2], t] <+: l.reverse) :
    ∃ p : Module.End k _, IsPieceStrand h.toEquatorialSphere p ∧
      ⇑p = alongWall (X := fun b i => (d.strand b i).obj) (regionProduct E d.regions).twist
        (η ≫ Δ[(w.mon E).X]) (h.toEquatorialSphere.back q.1 q.2) m n q.1 q'.1 q.2 q'.2 a a' := by
  let d' := h.toEquatorialSphere
  let r := decide (if q.2.1 = q'.2.1 then m < n else
    q.2.1 < q'.2.1 ↔ decide (m < d'.back q.1 q.2) = false) ^^ decide (m < d'.back q.1 q.2)
  have hp := alongWall_eq_alongPiece k (X := d'.obj) (regionProduct E d.regions).twist (r := r) rfl
    (m := m) (m' := n) (back := d'.back q.1 q.2) (i := q.2) (j := q'.2) (fun _ => by simp [r]) a a'
  have hp := funext fun f => (hp f).symm
  exact ⟨_, isPieceStrand_iff.2 ⟨_, _, _, _, l, m, n, u, t, w, s, a, a', hm, hn, ha, ha', hl, hi,
    hj, hp⟩, hp⟩

end Piece

open MonObj ComonObj in
/-- **Symmetries carry the strands along pieces of wall to such strands**: on the states of a
decorated sphere, the strand along a piece after the mapping cylinder of a symmetry is the strand
along the piece from which it comes before this cylinder. -/
theorem IsSymmetry.exists_isPieceStrand (hθ : IsRibbon (regionProduct E d.regions).twist)
    {β : BraidGroup (size d.marks)} {π : Equiv.Perm (Puncture d.marks)} {r : Puncture d.marks → ℤ}
    (hs : IsSymmetry d.around back d.sphere d.strand β π r)
    {ρ : ∀ b i, (d.strand b i).obj ≅ (d.strand b i).obj}
    (hρ : ∀ b i, (d.strand b i).IsTurn (r ⟨b, i⟩) (ρ b i)) {p : Module.End k _}
    (hp : IsPieceStrand h.toEquatorialSphere p) :
    ∃ p' : Module.End k _, IsPieceStrand h.toEquatorialSphere p' ∧ ∀ u,
      p (cylinderMap (ends_toPerm hs) ρ u) = cylinderMap (ends_toPerm hs) ρ (p' u) := by
  obtain ⟨q, q', l, m, n, u, t, w, s, a, a', hm, hn, ha, ha', hl, hi, hj, hp⟩ :
      ∃ (q q' : Puncture d.marks) (l : List ℕ) (m n u t : ℕ) (w : WallAmong P d.regions) (s : ℤˣ)
        (a : (w.mon E).X ⊗ (d.strand q.1 q.2).obj ⟶ (d.strand q.1 q.2).obj)
        (a' : (w.mon E).X ⊗ (d.strand q'.1 q'.2).obj ⟶ (d.strand q'.1 q'.2).obj),
        (d.around q.1 q.2)[m]? = some u ∧ (d.around q'.1 q'.2)[n]? = some t ∧
        (d.strand q.1 q.2).actions[m]? = some ⟨w, if q.1 then -1 else 1, a⟩ ∧
        (d.strand q'.1 q'.2).actions[n]? = some ⟨w, s, a'⟩ ∧
        IsPiece d.sphere {v | ∃ b, v ∈ d.marks b} l ∧ [(d.marks q.1)[q.2], u] <+: l ∧
        [(d.marks q'.1)[q'.2], t] <+: l.reverse ∧
        ⇑p = alongWall (X := fun b i => (d.strand b i).obj) (regionProduct E d.regions).twist
          (η ≫ Δ[(w.mon E).X]) (h.toEquatorialSphere.back q.1 q.2) m n q.1 q'.1 q.2 q'.2 a a' := by
    obtain ⟨b, c, i, j, h⟩ := isPieceStrand_iff.1 hp
    exact ⟨⟨b, i⟩, ⟨c, j⟩, h⟩
  obtain ⟨q₀, rfl⟩ := π.surjective q
  obtain ⟨q₀', rfl⟩ := π.surjective q'
  have hq (q) : ((π q).1, d.strand (π q).1 (π q).2) = (q.1, d.strand q.1 q.2) :=
    Prod.ext (hs.1 q).1 (hs.1 q).2.1
  have hlen (q : Puncture d.marks) : (d.around q.1 q.2).length = (d.strand q.1 q.2).walls.length :=
    (d.isPuncture q.1 q.2).label_ends.length_eq
  have hlenπ (q) : (d.around (π q).1 (π q).2).length = (d.around q.1 q.2).length := by
    rw [hlen, hlen, (hs.1 q).2.1]
  have hmod {q : Puncture d.marks} {m u : ℕ} (hm : (d.around q.1 q.2)[m]? = some u) :
      (d.around q.1 q.2)[((m : ℤ) % (d.around q.1 q.2).length).toNat]? = some u := by
    have := (List.getElem?_eq_some_iff.1 hm).1
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast, hm]
  -- the piece from which the given one comes
  have hJ := isJoined_inv (fun q q' m m' hj => (hs.2 q q' m m' hj).1)
    (show IsJoined d.around d.sphere (π q₀) (π q₀') m n from
      ⟨l, u, t, hmod hm, hmod hn, hl, hi, hj⟩)
  have hinv (q) : π⁻¹ (π q) = q := π.symm_apply_apply q
  rw [hinv, hinv] at hJ
  obtain ⟨l₀, u₀, t₀, hm₀, hn₀, hl₀, hi₀, hj₀⟩ := hJ
  have hbefore {q : Puncture d.marks} {m u₀ : ℕ} (hm₀ : (d.around q.1 q.2)[(((m : ℤ) - r q) %
      (d.around q.1 q.2).length).toNat]? = some u₀) :
      ∃ (m₀ : ℕ) (c : ℤ), (d.around q.1 q.2)[m₀]? = some u₀ ∧
        (m₀ : ℤ) + r q = m + c * (d.strand q.1 q.2).walls.length := by
    have hT : ((d.around q.1 q.2).length : ℤ) ≠ 0 := by
      have := (List.getElem?_eq_some_iff.1 hm₀).1
      omega
    refine ⟨_, -(((m : ℤ) - r q) / (d.around q.1 q.2).length), hm₀, ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hT), ← hlen, Int.emod_def]
    ring
  obtain ⟨m₀, c, hm₀, hc⟩ := hbefore hm₀
  obtain ⟨n₀, c', hn₀, hc'⟩ := hbefore hn₀
  have hxy := (hs.2 q₀ q₀' m₀ n₀ ⟨l₀, u₀, t₀, hmod hm₀, hmod hn₀, hl₀, hi₀, hj₀⟩).2
  have hway {q : Puncture d.marks} {m m₀ u : ℕ} {c : ℤ}
      (hm : (d.around (π q).1 (π q).2)[m]? = some u)
      (hc : (m₀ : ℤ) + r q = m + c * (d.strand q.1 q.2).walls.length) :
      way d.around back (π q) (m₀ + r q) = way d.around back (π q) m *
        FreeGroup.of (BraidGroup.toPerm _ β (place q)) ^ (-if q.1 then c else -c) := by
    have := (List.getElem?_eq_some_iff.1 hm).1
    rw [hc, ← hlen, ← hlenπ, way_add_mul d.around back (by omega), (hs.1 q).2.2, (hs.1 q).1]
    congr 2
    split_ifs <;> simp
  rw [hway hm hc, hway hn hc'] at hxy
  -- the turns of both strands
  have hε : pieceTurn q₀ q₀' m₀ n₀ + (if place q₀ < place q₀' then 1 else 0) =
      pieceTurn (π q₀) (π q₀') m n + (if BraidGroup.toPerm _ β (place q₀) <
        BraidGroup.toPerm _ β (place q₀') then 1 else 0) + if place q₀ = place q₀' then
          (if q₀'.1 then c' else -c') - (if q₀.1 then c else -c) else 0 := by
    have hm₁ := (List.getElem?_eq_some_iff.1 hm).1
    have hn₁ := (List.getElem?_eq_some_iff.1 hn).1
    have hm₂ := (List.getElem?_eq_some_iff.1 hm₀).1
    have hn₂ := (List.getElem?_eq_some_iff.1 hn₀).1
    rw [hlenπ] at hm₁ hn₁
    rw [← hlen] at hc hc'
    rw [pieceTurn, pieceTurn, (hs.1 q₀).2.2, (hs.1 q₀').2.2]
    by_cases hqq : place q₀ = place q₀'
    · obtain rfl := bijective_place.1 hqq
      obtain ⟨h₁, h₂⟩ := ite_lt_turned (T := (d.around q₀.1 q₀.2).length) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hc hc'
      simp only [Nat.cast_lt] at h₁ h₂
      by_cases hb : q₀.1 = true
      · simp [(hs.1 q₀).1, hb, h₁]
      · simp [(hs.1 q₀).1, hb, h₂]
        ring
    · have hqq' := (BraidGroup.toPerm _ β).injective.ne hqq
      have h₁ := lt_or_gt_of_ne hqq
      have h₂ := lt_or_gt_of_ne hqq'
      simp only [if_neg hqq, if_neg hqq']
      split_ifs <;> omega
  -- the strands on the equator
  let T := (Equiv.ofBijective _ (bijective_place (marks := d.marks))).piCongrLeft
    (fun i => endRow d i ⟶ endRow d i) fun q =>
      eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)) ≫
        bentTurn StrandLabel.obj (q.1, d.strand q.1 q.2) (ρ q.1 q.2) ≫
          eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)).symm
  have hT (q) : T (place q) = eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)) ≫
      bentTurn StrandLabel.obj (q.1, d.strand q.1 q.2) (ρ q.1 q.2) ≫
        eqToHom (congrArg (endObj StrandLabel.obj) (ends_place q)).symm :=
    Equiv.piCongrLeft_apply_apply _ _ _ _
  obtain ⟨a₀, φ, ψ, ha₀, hφ, hψ, e⟩ := exists_turnedEnd hθ (hq q₀) (hρ q₀.1 q₀.2)
    (hlen q₀ ▸ (List.getElem?_eq_some_iff.1 hm₀).1) hc ha (hT q₀)
  obtain ⟨a₀', φ', ψ', ha₀', hφ', hψ', e'⟩ := exists_turnedEnd hθ (hq q₀') (hρ q₀'.1 q₀'.2)
    (hlen q₀' ▸ (List.getElem?_eq_some_iff.1 hn₀).1) hc' ha' (hT q₀')
  rw [(hs.1 q₀).1] at ha₀
  obtain ⟨p', hp', hp₀⟩ := exists_pieceStrand (h := h) hm₀ hn₀ ha₀ ha₀' hl₀ hi₀ hj₀
  refine ⟨p', hp', fun f => (equatorEquiv d).injective ?_⟩
  have h₁ := equatorEquiv_piece (h := h) hθ hm hn ha ha' hl hi hj hψ hψ'
    (cylinderMap (ends_toPerm hs) ρ f)
  have h₂ := equatorEquiv_piece (h := h) hθ hm₀ hn₀ ha₀ ha₀' hl₀ hi₀ hj₀
    ((hs.1 q₀).1 ▸ hφ) hφ' f
  have h₃ := comp_alongWay_rowHom_braidMor hθ (η ≫ Δ[(w.mon E).X]) T β
    (fun i => congrArg (endObj StrandLabel.obj) (ends_toPerm hs i)) e e'
    (x := (way d.around back q₀ m₀)⁻¹ * way d.around back q₀' n₀)
    (y := (way d.around back (π q₀) m)⁻¹ * way d.around back (π q₀') n) (by
      convert hxy using 2
      group) hε (equatorEquiv d f)
  have h₄ := equatorEquiv_cylinderMap hT (ends_toPerm hs)
  refine ((congrArg (equatorEquiv d) (congrFun hp _)).trans h₁).trans (Eq.trans ?_ (h₄ _).symm)
  rw [h₄ f, congrFun hp₀ f, h₂, (hs.1 q₀).2.2, (hs.1 q₀').2.2]
  exact h₃.symm

end DefectTQFT.RTDefect

end
