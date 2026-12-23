import Canon.CobordismSingularities.Structured.Proofs.Collar.CollarReps
import Canon.CobordismSingularities.Structured.Proofs.Collar.IdentifiedReps
import Canon.CobordismSingularities.Structured.Proofs.Collar.Recorded
import Canon.CobordismSingularities.Structured.Proofs.Excision.CollarBelow
import Canon.CobordismSingularities.Structured.Proofs.Excision.LinkData

/-!
# The walls of a collar family as a function of moved points and frames

Over a point below the deepest stratum, or on it, a collar family has one class of
representatives: the value there or the recorded one, which near the wall is the value with its
radial vector.  When rotations move every frame, a point and a frame so determine walls.  These
walls record the family; at the moved points of its shadow the identified representatives are
those of the values and of the recorded classes, and the products with the links over them lie in
the strata.

## Main definitions

* `CobordismSingularities.Collar.IsRepresentedAt τ z r`: `r` is what `τ` has over `z`.
* `CobordismSingularities.Collar.collarWalls τ`: the walls of points and frames.

## Main results

* `CobordismSingularities.Collar.isRecordedBy_collarWalls`: they record the family.
* `CobordismSingularities.Collar.mem_identifiedReps_collarWalls_top`,
  `mem_identifiedReps_collarWalls_collar`: the identified representatives.
* `CobordismSingularities.Collar.exists_product_collarWalls`: their products are the strata over
  the identified points.
-/

open CategoryTheory Set Canon.Bordism
open CobordismLow.Opens (value)
open CobordismSingularities.Excision (collarCoords coordPart fold IsStandIn)
open CobordismSingularities.Structured.Excision (ConfigShape ConfigValue StratumRep StratumValue
  Walls IsWalls IsConfig IsCollarFamily IsLinkData rotWalls mkValue mkValue_eq_iff forgetCollar
  collarType codim foldedPoint foldedCoord productSet wallPoint)

noncomputable section

namespace CobordismSingularities.Collar

open CobordismLow

variable {n k m : ℕ} {K : Fin n → ℕ} {a : SimplexCategory} {X : ConfigShape n (k + 1)}
  (τ : StructuredFamily (fieldStructure (collarType X)) m K a)

/-- `r` represents what `τ` has over `z`: the value of a point of the deepest stratum there or the
class recorded at a point over it. -/
def IsRepresentedAt (z : Point n a.len) (r : StratumRep X (Fin.last k).succ) : Prop :=
  (∃ β, (z, mkValue (Fin.last k).succ r) ∈ Structured.Excision.strata (forgetCollar τ) β) ∨
    ∃ p : τ.family.total,
      Excision.collarPoint k p.1 = z ∧ (value τ p).2.get = some (Quotient.mk _ r)

open scoped Classical in
/-- The walls of `τ` over a point, seen in a frame. -/
def collarWalls (z : Point n a.len) (u : X.Frame (Fin.last k).succ) : Walls n :=
  if h : ∃ r, IsRepresentedAt τ z r ∧ r.frame = u then h.choose.walls else fun _ ↦ ∅

variable {τ}

/-- Any representative of a class may be taken. -/
theorem IsRepresentedAt.smul {z : Point n a.len} {r : StratumRep X (Fin.last k).succ}
    (h : IsRepresentedAt τ z r)
    (g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ) : IsRepresentedAt τ z (g • r) := by
  rcases h with ⟨β, hβ⟩ | ⟨p, hp, hr⟩
  · exact Or.inl ⟨β, by rwa [mkValue_eq_iff.2 ⟨g, rfl⟩]⟩
  · refine Or.inr ⟨p, hp, hr.trans (congrArg some ?_)⟩
    exact (Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩) :
      (Quotient.mk _ (g • r) : StratumValue X (Fin.last k).succ) = Quotient.mk _ r).symm

/-- A folded point of the deepest stratum uses only the coordinates of that stratum and is the
point of the collar of its points. -/
theorem collarPoint_eq_of_foldedPoint (hc : IsConfig (forgetCollar τ)) {β : Fin m}
    {p : τ.family.total} (hp : p.1 ∈ τ.family.part β) {z : Point n a.len}
    {r : StratumRep X (Fin.last k).succ}
    (h : foldedPoint p.1 (value (forgetCollar τ) p) = (z, mkValue (Fin.last k).succ r)) :
    Excision.collarPoint k p.1 = z ∧ (∀ q ∉ stratumCoords (k + 1) (k + 1), z.1.1 q = 0) ∧
      wallPoint k p.1 = z := by
  have hv : value (forgetCollar τ) p = mkValue (Fin.last k).succ r := congrArg Prod.snd h
  have hcod : codim (value (forgetCollar τ) p) = k + 1 := by rw [hv]; rfl
  have hz : z.1.1 = coordPart n p.1.1.1 := by
    rw [← Structured.Excision.foldedCoord_eq_coordPart hcod p.1.1.1]
    exact (congrArg (fun w : Point n a.len × ConfigValue X ↦ w.1.1.1) h).symm
  have hsupp : ∀ q ∉ stratumCoords (k + 1) (k + 1), z.1.1 q = 0 := fun q hq ↦ by
    rw [hz]
    exact (hc β).support p hp q (by rwa [hcod])
  have hcol : Excision.collarPoint k p.1 = z := by
    refine Prod.ext (Prod.ext (funext fun q ↦ ?_) (congrArg (fun w ↦ w.1.1.2) h))
      (congrArg (fun w ↦ w.1.2) h)
    show (collarCoords k).indicator (fold 1 (coordPart n p.1.1.1)) q = z.1.1 q
    rw [← hz]
    by_cases hq : q ∈ collarCoords k
    · rw [indicator_of_mem hq]
      by_cases h0 : q < 1
      · simp [fold, show q = 0 by omega, hsupp 0 (Structured.Excision.zero_notMem_stratumCoords k)]
      · simp [fold, h0]
    · rw [indicator_of_notMem hq, hsupp q fun h ↦ hq (Or.inr h)]
  refine ⟨hcol, hsupp, ?_⟩
  refine Prod.ext (Prod.ext ?_ (congrArg (fun w ↦ w.1.1.2) h)) (congrArg (fun w ↦ w.1.2) h)
  show Function.update (Excision.collarPoint k p.1).1.1 0 0 = z.1.1
  rw [hcol, ← hsupp 0 (Structured.Excision.zero_notMem_stratumCoords k)]
  exact Function.update_eq_self 0 z.1.1

/-- Over one point of the deepest stratum lies one value, in one part. -/
theorem eq_of_mem_strata_top (hc : IsConfig (forgetCollar τ)) {β β' : Fin m} {z : Point n a.len}
    {r r' : StratumRep X (Fin.last k).succ}
    (h : (z, mkValue (Fin.last k).succ r) ∈ Structured.Excision.strata (forgetCollar τ) β)
    (h' : (z, mkValue (Fin.last k).succ r') ∈ Structured.Excision.strata (forgetCollar τ) β') :
    β = β' ∧ mkValue (Fin.last k).succ r = mkValue (Fin.last k).succ r' := by
  obtain ⟨⟨⟨y, t⟩, s⟩, hp, e⟩ := h
  obtain ⟨⟨⟨y', t'⟩, s'⟩, hp', e'⟩ := h'
  obtain ⟨hz, hv⟩ := Prod.ext_iff.1 e
  obtain ⟨hz', hv'⟩ := Prod.ext_iff.1 e'
  obtain rfl : t' = t := (congrArg (fun w : Point n a.len ↦ w.1.2) (hz'.symm.trans hz) :)
  obtain rfl : s' = s := (congrArg (fun w : Point n a.len ↦ w.2) (hz'.symm.trans hz) :)
  have hcod : codim (value (forgetCollar τ) ⟨_, τ.family.mem_total_of_mem_part hp⟩) = k + 1 := by
    exact (congrArg codim hv).symm
  have hcod' : codim (value (forgetCollar τ) ⟨_, τ.family.mem_total_of_mem_part hp'⟩) = k + 1 := by
    exact (congrArg codim hv').symm
  obtain ⟨hmem, hval⟩ := (hc β).invariant ⟨_, τ.family.mem_total_of_mem_part hp⟩ hp y'
    (by rw [hcod, ← hcod']; exact (hc β').standIn ⟨_, τ.family.mem_total_of_mem_part hp'⟩ hp')
    (by
      rw [Structured.Excision.foldedCoord_eq_coordPart hcod,
        Structured.Excision.foldedCoord_eq_coordPart hcod]
      have := congrArg (fun w : Point n a.len ↦ w.1.1) (hz'.symm.trans hz)
      simpa only [Structured.Excision.foldedCoord_eq_coordPart hcod,
        Structured.Excision.foldedCoord_eq_coordPart hcod'] using this)
  refine ⟨?_, hv.trans (hval.symm.trans hv'.symm)⟩
  by_contra hne
  exact Set.disjoint_left.1 (τ.family.disjoint hne) hmem hp'

section Unique

variable (hk : k < n) (hX : IsLinkData X) (hc : IsConfig (forgetCollar τ)) (hτ : IsCollarFamily τ)
  {z : Point n a.len} {r r' : StratumRep X (Fin.last k).succ}

include hX in
/-- Representatives of one class with one frame are equal. -/
theorem eq_of_smul_eq {g : Matrix.orthogonalGroup (Fin (n - (Fin.last k).succ)) ℝ}
    (hg : g • r' = r) (hf : r'.frame = r.frame) : r' = r := by
  obtain rfl : g = 1 := hX.eq_one_of_smul_eq _ g r.frame (by
    conv_lhs => rw [← hf]
    exact congrArg Structured.Excision.Rep.frame hg)
  rwa [one_smul] at hg

include hc hτ in
/-- Over a point of the deepest stratum the recorded class is the value with its radial vector. -/
theorem get_eq_addRadial_of_top {β : Fin m}
    (h : (z, mkValue (Fin.last k).succ r) ∈ Structured.Excision.strata (forgetCollar τ) β)
    {p : τ.family.total} (hp : Excision.collarPoint k p.1 = z)
    {q : StratumValue X (Fin.last k).succ}
    (hq : (value τ p).2.get = some q) : q = Quotient.mk _ (r.addRadial (k + 1)) := by
  obtain ⟨q₀, hq₀, he⟩ := h
  obtain ⟨hcol, hsupp, hwall⟩ := collarPoint_eq_of_foldedPoint hc
    (p := ⟨q₀, τ.family.mem_total_of_mem_part hq₀⟩) hq₀ he.symm
  have htime : timeParam p.1 = timeParam z :=
    (congrArg timeParam hp : timeParam (Excision.collarPoint k p.1) = timeParam z)
  obtain ⟨β', hβ'⟩ := mem_iUnion.1 p.2
  obtain ⟨O, -, hmem, c, hc₀, hw⟩ := hτ.wall (timeParam p.1)
    ((τ.family.isBordismFamily β').mem_box p.1 hβ')
  have hz0 : z.1.1 0 = 0 := hsupp 0 (Structured.Excision.zero_notMem_stratumCoords k)
  have habs : |coordPart n p.1.1.1 0| = 0 := by
    have := congrFun (congrArg (fun w : Point n a.len ↦ w.1.1) hp) 0
    rw [hz0] at this
    simpa [Excision.collarPoint, fold, show (0 : ℕ) ∈ collarCoords k from Or.inl rfl] using this
  have hwp : Excision.collarPoint k q₀ = wallPoint k p.1 := by
    rw [hcol]
    refine Prod.ext (Prod.ext ?_ (congrArg Prod.fst htime).symm) (congrArg Prod.snd htime).symm
    show z.1.1 = Function.update (Excision.collarPoint k p.1).1.1 0 0
    rw [hp, ← hz0, Function.update_eq_self]
  exact Option.some_injective _ (hq.symm.trans (hw p ⟨q₀, τ.family.mem_total_of_mem_part hq₀⟩ hmem
    (codim_le_of_get hτ hq) (habs.trans_lt hc₀) hwp r (congrArg Prod.snd he).symm))

include hX hc hτ

/-- **One wall datum.**  Over one point representatives with one frame have the same walls. -/
theorem walls_eq_of_isRepresentedAt (h : IsRepresentedAt τ z r) (h' : IsRepresentedAt τ z r')
    (hf : r'.frame = r.frame) : r'.walls = r.walls := by
  rcases h with ⟨β, hβ⟩ | ⟨p, hp, hr⟩ <;> rcases h' with ⟨β', hβ'⟩ | ⟨p', hp', hr'⟩
  · obtain ⟨g, hg⟩ := mkValue_eq_iff.1 (eq_of_mem_strata_top hc hβ hβ').2
    rw [eq_of_smul_eq hX hg hf]
  · obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact (get_eq_addRadial_of_top hc hτ hβ hp' hr').symm)
    exact (congrArg Structured.Excision.Rep.walls (eq_of_smul_eq hX hg hf) :)
  · obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact (get_eq_addRadial_of_top hc hτ hβ' hp hr))
    exact (congrArg Structured.Excision.Rep.walls
      (eq_of_smul_eq (r := r) (r' := r'.addRadial (k + 1)) hX hg hf) :)
  · obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact (Option.some_injective _ (hr.symm.trans ((get_eq_of_collarPoint_eq hτ
        (codim_le_of_get hτ hr') (codim_le_of_get hτ hr) (hp.trans hp'.symm)).trans hr'))))
    rw [eq_of_smul_eq hX hg hf]

/-- The walls over a point in the frame of a representative are its walls. -/
theorem collarWalls_eq (h : IsRepresentedAt τ z r) : collarWalls τ z r.frame = r.walls := by
  have h' : ∃ r', IsRepresentedAt τ z r' ∧ r'.frame = r.frame := ⟨r, h, rfl⟩
  rw [collarWalls, dif_pos h']
  exact walls_eq_of_isRepresentedAt hX hc hτ h h'.choose_spec.1 h'.choose_spec.2

/-- **The walls record the family.** -/
theorem isRecordedBy_collarWalls : IsRecordedBy τ (collarWalls τ) where
  top β _ _ hr := collarWalls_eq hX hc hτ (Or.inl ⟨β, hr⟩)
  collar p _ hr := collarWalls_eq hX hc hτ (Or.inr ⟨p, rfl, hr⟩)

end Unique

section Shadow

variable (hk : k < n) (hX : IsLinkData X) (hc : IsConfig (forgetCollar τ)) (hτ : IsCollarFamily τ)
  {σ : StructuredFamily
    (fieldStructure (classType (pointShape n k) (X.Frame (Fin.last k).succ))) m K a}
  (hs : IsShadow σ τ) {β : Fin m} {z : Point n a.len × StratumRep X (Fin.last k).succ}

include hX hc hτ hs

/-- The identified points of the wall are the points of the deepest stratum with the
representatives of their values. -/
theorem mem_identifiedReps_collarWalls_top :
    z ∈ identifiedReps σ (collarWalls τ) β (k + 1) ↔
      (z.1, mkValue (Fin.last k).succ z.2) ∈ Structured.Excision.strata (forgetCollar τ) β := by
  rw [mem_identifiedReps_iff, hs.top]
  constructor
  · rintro ⟨⟨r, hr, hmem⟩, hw⟩
    simp only [collarFrameClass, Prod.ext_iff] at hr
    have e : collarWalls τ z.1 r.frame = r.walls := collarWalls_eq hX hc hτ (Or.inl ⟨β, hmem⟩)
    rw [hr.2, ← hw] at e
    rwa [show z.2 = r from Structured.Excision.Rep.ext hr.2.symm hr.1.symm e]
  · exact fun h ↦ ⟨⟨z.2, rfl, h⟩, (collarWalls_eq hX hc hτ (Or.inl ⟨β, h⟩)).symm⟩

/-- The identified points next to the wall are the points of the collar with the representatives
of the recorded classes. -/
theorem mem_identifiedReps_collarWalls_collar :
    z ∈ identifiedReps σ (collarWalls τ) β k ↔
      ∃ p : τ.family.total, p.1 ∈ τ.family.part β ∧ Excision.collarPoint k p.1 = z.1 ∧
        (value τ p).2.get = some (Quotient.mk _ z.2) := by
  rw [mem_identifiedReps_iff, hs.collar]
  constructor
  · rintro ⟨⟨p, hp, r, hget, hr, hcol⟩, hw⟩
    simp only [collarFrameClass, Prod.ext_iff] at hr
    have e : collarWalls τ z.1 r.frame = r.walls :=
      collarWalls_eq hX hc hτ (Or.inr ⟨_, hcol, hget⟩)
    rw [hr.2, ← hw] at e
    exact ⟨⟨p, _⟩, hp, hcol,
      by rwa [show z.2 = r from Structured.Excision.Rep.ext hr.2.symm hr.1.symm e]⟩
  · rintro ⟨⟨p, hpt⟩, hp, hcol, hget⟩
    exact ⟨⟨p, hp, z.2, hget, rfl, hcol⟩,
      (collarWalls_eq hX hc hτ (Or.inr ⟨_, hcol, hget⟩)).symm⟩

include hk

/-- **The strata over an identified point.**  Over an identified point a representative with the
same frame and walls has wall maps, and its product with the links is the set of the points of
codimension at most `k` of the strata of the part over it. -/
theorem exists_product_collarWalls {c : ℕ} (hz : z ∈ identifiedReps σ (collarWalls τ) β c) :
    timeParam z.1 ∈ τ.family.intervals.box ∧ (∀ q ∉ collarCoords k, z.1.1.1 q = 0) ∧
      ∃ r : StratumRep X (Fin.last k).succ, r.frame = z.2.frame ∧ r.walls = z.2.walls ∧
        (c = k → r = z.2) ∧ IsWalls (Fin.last k) r ∧
        (∀ (d : Fin n), ∀ q ∉ collarCoords k, (r.vec d).1 q = 0) ∧
        (∀ z' ∈ productSet (Fin.last k) {(z.1, r)},
          z' ∈ Structured.Excision.strata (forgetCollar τ) β) ∧
        ∀ z' ∈ Structured.Excision.strata (forgetCollar τ) β, codim z'.2 ≤ k →
          (∀ q ∈ collarCoords k, z'.1.1.1 q = z.1.1.1 q) → timeParam z'.1 = timeParam z.1 →
            z' ∈ productSet (Fin.last k) {(z.1, r)} := by
  rcases eq_or_eq_of_mem_identifiedReps hz with rfl | rfl
  · obtain ⟨p, hp, hcol, hget⟩ := (mem_identifiedReps_collarWalls_collar hX hc hτ hs).1 hz
    have hle := codim_le_of_get hτ hget
    obtain ⟨β₀, -, hw₀, hall, hex⟩ := hτ.product p hle (mem_univ _)
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.1
      (Quotient.exact (Option.some_injective _ (hget.symm.trans
        ((hall p rfl hle).2 (mem_univ _)))))
    refine ⟨?_, fun q hq ↦ ?_, z.2, rfl, rfl, fun _ ↦ rfl, ?_, fun d q hq ↦ ?_, fun z' hz' ↦ ?_,
      fun z' hz' hle' hcoord htime ↦ ?_⟩
    · rw [← hcol]
      exact (τ.family.isBordismFamily β).mem_box p.1 hp
    · rw [← hcol]
      exact indicator_of_notMem hq _
    · rw [← hg]
      exact hw₀.smul g
    · obtain ⟨⟨zS, -, -, -, hv⟩, -⟩ := mem_identifiedReps_iff.1 hz
      rw [show z.2.vec = moveFrame c zS.2.1.2 from congrArg Prod.fst hv]
      exact collarMove_eq_zero _ hq
    · rw [← hcol, ← hg, Structured.Excision.productSet_smul] at hz'
      obtain ⟨q, hq, rfl⟩ := hex z' hz'
      refine ⟨q.1, hτ.part p q hle ?_ (mem_univ _) hq β hp, rfl⟩
      exact Structured.Excision.codim_le_of_mem_productSet hz'
    · obtain ⟨q, hq, rfl⟩ := hz'
      have hqcol : Excision.collarPoint c q = Excision.collarPoint c p.1 := by
        rw [hcol]
        refine Prod.ext (Prod.ext (funext fun x ↦ ?_) (congrArg Prod.fst htime :))
          (congrArg Prod.snd htime :)
        by_cases hx : x ∈ collarCoords c
        · rw [Structured.Excision.collarPoint_apply hle' hx]
          exact hcoord x hx
        · show (collarCoords c).indicator _ x = _
          rw [indicator_of_notMem hx, ← hcol]
          exact (indicator_of_notMem hx _).symm
      have h := (hall ⟨q, τ.family.mem_total_of_mem_part hq⟩ hqcol hle').1
      rwa [hcol, ← Structured.Excision.productSet_smul _ g, show g • β₀ = z.2 from hg] at h
  · have hmem := (mem_identifiedReps_collarWalls_top hX hc hτ hs).1 hz
    obtain ⟨q, hq, he⟩ := hmem
    obtain ⟨hcol, hsupp, -⟩ := collarPoint_eq_of_foldedPoint hc
      (p := ⟨q, τ.family.mem_total_of_mem_part hq⟩) hq he.symm
    have hbox : timeParam z.1 ∈ τ.family.intervals.box := by
      rw [← hcol]
      exact (τ.family.isBordismFamily β).mem_box q hq
    refine ⟨hbox, fun p hp ↦ hsupp p fun h ↦ hp (Or.inr h),
      z.2.addRadial (k + 1), rfl, rfl, fun h ↦ absurd h (by omega),
      (hc.isCollarRep (by omega) (q := ⟨q, τ.family.mem_total_of_mem_part hq⟩)
        (congrArg Prod.snd he).symm).2,
      fun d ↦ ((hc.isCollarRep (by omega) (q := ⟨q, τ.family.mem_total_of_mem_part hq⟩)
        (congrArg Prod.snd he).symm).1.2.1 d).1, fun z' hz' ↦ ?_, fun z' hz' hle' hcoord htime ↦ ?_⟩
    · obtain ⟨O, -, hO, ε, hε, hcone⟩ := (hc β).collar (Fin.last k) _ hbox
      have hrad : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 := Nat.sub_self _
      have hle := Structured.Excision.codim_le_of_mem_productSet hz'
      obtain ⟨_, rfl, j, e, rE, hE, pt, r', hover, h₁, h₂⟩ := hz'
      have hpt : pt 0 = 0 :=
        (((hc.isCollarRep (by omega) (q := ⟨q, τ.family.mem_total_of_mem_part hq⟩)
          (congrArg Prod.snd he).symm).2).support j _ hover.offset 0
            (Structured.Excision.notMem_range_linkCoord_of_collar (Or.inl rfl))).1
      refine (hcone z' (by rw [h₁]; exact hO) (by simpa using hle) ?_).2 ?_
      · rw [h₁, hrad]
        simpa [hpt, hsupp 0 (Structured.Excision.zero_notMem_stratumCoords k)] using hε
      · refine ⟨_, ⟨(z.1, mkValue (Fin.last k).succ z.2), ⟨q, hq, he⟩, z.2, rfl, 0, le_rfl, ?_⟩,
          j, e, rE, hE, pt, r', hover, h₁, h₂⟩
        simp
    · obtain ⟨O, -, hO, ε, hε, hcone⟩ := (hc β).collar (Fin.last k) _ hbox
      have hrad : radialCoord (k + 1) ((Fin.last k : Fin (k + 1)) : ℕ) = 0 := Nat.sub_self _
      have hz00 : z.1.1.1 0 = 0 := hsupp 0 (Structured.Excision.zero_notMem_stratumCoords k)
      have hz'0 : z'.1.1.1 0 = 0 := (hcoord 0 (Or.inl rfl)).trans hz00
      obtain ⟨_, ⟨zS, hS, rS, hrS, a₀, -, rfl⟩, j, e, rE, hE, pt, r', hover, h₁, h₂⟩ :=
        (hcone z' (by rw [htime]; exact hO) (by simpa using hle') (by rwa [hrad, hz'0])).1 hz'
      obtain ⟨q', hq', he'⟩ := hS
      obtain ⟨-, hsupp', -⟩ := collarPoint_eq_of_foldedPoint hc
        (p := ⟨q', τ.family.mem_total_of_mem_part hq'⟩) (r := rS) (z := zS.1) hq'
        (he'.symm.trans (Prod.ext rfl hrS))
      have hpt : ∀ x ∈ collarCoords k, pt x = 0 := fun x hx ↦
        (((hc.isCollarRep (by omega) (q := ⟨q', τ.family.mem_total_of_mem_part hq'⟩)
          (((congrArg Prod.snd he').symm.trans hrS))).2).support j _ hover.offset x
            (Structured.Excision.notMem_range_linkCoord_of_collar hx)).1
      have hx : ∀ x, z'.1.1.1 x =
          pt x + ((Pi.single (radialCoord (k + 1) (Fin.last k : Fin (k + 1))) a₀ : ℕ → ℝ) x +
            zS.1.1.1 x) := fun x ↦ congrFun (congrArg (fun w : Point n a.len ↦ w.1.1) h₁) x
      have ha : a₀ = 0 := by
        have h := hx 0
        rw [hrad, hz'0, hpt 0 (Or.inl rfl),
          hsupp' 0 (Structured.Excision.zero_notMem_stratumCoords k), Pi.single_eq_same] at h
        linarith
      subst ha
      have hzS : zS.1 = z.1 := by
        refine Prod.ext (Prod.ext (funext fun x ↦ ?_) ?_) ?_
        · by_cases hxt : x ∈ stratumCoords (k + 1) (k + 1)
          · have hxc : _ ∈ collarCoords k := Or.inr hxt
            have h := hx x
            rw [hcoord x hxc, hpt x hxc] at h
            simpa using h.symm
          · rw [hsupp' x hxt, hsupp x hxt]
        · exact (congrArg (fun w : Point n a.len ↦ w.1.2) h₁).symm.trans
            (congrArg Prod.fst htime :)
        · exact (congrArg (fun w : Point n a.len ↦ w.2) h₁).symm.trans
            (congrArg Prod.snd htime :)
      have hval : mkValue (Fin.last k).succ rS = mkValue (Fin.last k).succ z.2 :=
        (eq_of_mem_strata_top hc (r := rS) ⟨q', hq', by rw [← hzS, ← hrS]; exact he'⟩
          ⟨q, hq, he⟩).2
      obtain ⟨g, hg⟩ := mkValue_eq_iff.1 hval
      rw [← Structured.Excision.productSet_smul _ g (z.2.addRadial (k + 1)),
        ← Structured.Excision.Rep.addRadial_smul, hg]
      refine ⟨_, rfl, j, e, rE, hE, pt, r', hover, h₁.trans ?_, h₂⟩
      simp [hzS]

end Shadow

end CobordismSingularities.Collar
