/-
The two ways to make a figure eight of a circle that is born.
-/
import Canon.ClarkMorrisonWalker.MoveOneTwo.Witnesses.PositiveCurlEquiv
import Canon.ClarkMorrisonWalker.StepMap.Witnesses.ArcDependence
import Canon.ClarkMorrisonWalker.StepMap.Witnesses.RelabelIso
import Canon.Lemmas.ClarkMorrisonWalker.CircleMorphisms
import Canon.Lemmas.ClarkMorrisonWalker.ColourSum

/-!
# The figure eight

A circle that is born and gets a positive curl becomes a figure eight.  Either lobe of the figure
may be the curl, and the maps of the two ways differ by the factor `-ω⁻²`: movie move 12 of Clark,
Morrison and Walker with a positive crossing.  So they agree where `ω ^ 2 = -1`.

## Main results

* `ClarkMorrisonWalker.FigureEight.chainEntry_turn_eq_smul`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum

namespace FigureEight

open BarNatan BarNatan.MovieSanity Diagram.PD CurlPictures CurlMerge PositiveCurl
  DisorientedSurface
open CurlRemoval (single single_self single_of_not)
open OrientedTangleDiagram (strand kink)
open SplitSlide (ofSurface_comp)

set_option synthInstance.maxSize 65536
set_option backward.isDefEq.respectTransparency false

/-! ### Surfaces over circles -/

section surfaces

variable {C : Type} {S T : DisorientedSmoothing} {Y : DisorientedSurface S T} {d : Y.Region → ℕ}

local instance [Fintype C] [Finite C] : Fintype (DisorientedSmoothing.ofCircles C).Circle :=
  inferInstanceAs (Fintype C)

local instance [DecidableEq C] [Finite C] :
    DecidableEq (DisorientedSmoothing.ofCircles C).Circle :=
  inferInstanceAs (DecidableEq C)

local instance [Finite C] : Fintype (DisorientedSmoothing.ofCircles C).Source :=
  inferInstanceAs (Fintype PEmpty)

local instance [Finite C] : DecidableEq (DisorientedSmoothing.ofCircles C).Source :=
  inferInstanceAs (DecidableEq PEmpty)

local instance [Finite C] : Fintype (DisorientedSmoothing.ofCircles C).Sink :=
  inferInstanceAs (Fintype PEmpty)

local instance [Finite C] : DecidableEq (DisorientedSmoothing.ofCircles C).Sink :=
  inferInstanceAs (DecidableEq PEmpty)

local instance : Fintype DisorientedSmoothing.empty.Circle := inferInstanceAs (Fintype PEmpty)

local instance : DecidableEq DisorientedSmoothing.empty.Circle :=
  inferInstanceAs (DecidableEq PEmpty)

local instance : Fintype DisorientedSmoothing.empty.Source := inferInstanceAs (Fintype PEmpty)

local instance : DecidableEq DisorientedSmoothing.empty.Source :=
  inferInstanceAs (DecidableEq PEmpty)

local instance : Fintype DisorientedSmoothing.empty.Sink := inferInstanceAs (Fintype PEmpty)

local instance : DecidableEq DisorientedSmoothing.empty.Sink :=
  inferInstanceAs (DecidableEq PEmpty)

local instance [Fintype Y.Region] : Fintype (Y.withDots d).Region :=
  inferInstanceAs (Fintype Y.Region)

local instance [DecidableEq Y.Region] : DecidableEq (Y.withDots d).Region :=
  inferInstanceAs (DecidableEq Y.Region)

local instance [Fintype Y.Seam] : Fintype (Y.withDots d).Seam := inferInstanceAs (Fintype Y.Seam)

local instance [DecidableEq Y.Seam] : DecidableEq (Y.withDots d).Seam :=
  inferInstanceAs (DecidableEq Y.Seam)

/-- Between nothing and circles there are no marks. -/
def noMark [Finite C]
    (m : EndMark DisorientedSmoothing.empty (DisorientedSmoothing.ofCircles C)) : PEmpty.{1} :=
  m.elim (Sum.elim PEmpty.elim PEmpty.elim) (Sum.elim PEmpty.elim PEmpty.elim)

/-- The disc over a circle. -/
@[reducible] def bowl : DisorientedSurface DisorientedSmoothing.empty one :=
  ofTable (Z := PEmpty) (K := Unit) noMark (fun _ => ()) (fun _ => 1) (fun _ => ())
    (fun _ => inr (inl ())) (by unfold IsTable; decide +kernel)

/-- The discs over two circles. -/
@[reducible] def bowls : DisorientedSurface DisorientedSmoothing.empty two :=
  ofTable (Z := PEmpty) (K := Bool) noMark
    (fun | inl c => c.elim | inr (inl b) => b | inr (inr z) => z.1.elim) (fun _ => 1)
    (fun | inl c => c.elim | inr (inl b) => b | inr (inr z) => z.1.elim)
    (fun b => inr (inl b)) (by unfold IsTable; decide +kernel)

/-- One dot on the region `k`. -/
abbrev dotOn (k : Bool) : Bool → ℕ := fun b => if b = k then 1 else 0

/-- A disc whose circle splits into two circles is the two discs over them. -/
theorem bowl_cup (k : Bool) :
    (bowl.comp (cup.withDots (dotOn k))).IsHomeomorphic (bowls.withDots (dotOn k)) := by
  refine comp_isHomeomorphic_of_check (φ := Sum.elim id id) (φ' := PEmpty.elim)
    (ψ := Sum.elim (fun _ => true) id) (ψ' := inr) ?_
  unfold IsGluing
  cases k <;> decide +kernel

/-- The exchange of two circles. -/
def exchange : SmoothingIso two two where
  circle := Equiv.boolNot
  source := Equiv.refl _
  sink := Equiv.refl _
  interval_source s := s.elim

/-- Exchanging the circles moves the dot to the other disc. -/
theorem bowls_exchange (k : Bool) :
    ((bowls.withDots (dotOn k)).carry (SmoothingIso.refl _) exchange).IsHomeomorphic
      (bowls.withDots (dotOn !k)) := by
  refine ⟨Equiv.refl _, Equiv.boolNot, fun m => (noMark m).elim, fun p => ?_, fun _ => rfl,
    fun r => ?_⟩
  · rcases p with c | c | ⟨z, -⟩
    exacts [c.elim, Bool.not_not c, z.elim]
  · cases k <;> cases r <;> rfl

end surfaces

section algebra

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The discs over two circles with a dot on the one over the circle `k`. -/
abbrev dotted (k : Bool) :
    (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ DisCob.of two :=
  DisCob.ofSurface (bowls.withDots (dotOn k))

/-- A disc whose circle gets a positive curl: the difference of two discs with a dot on one of
them, with the coefficient of the curl. -/
theorem bowl_twoTerms (dir : Bool) :
    (DisCob.ofSurface bowl : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) ≫
        twoTerms dir R ω = dotted false - kinkDotCoeff R ω dir • dotted true := by
  have h₀ : (fun b : Bool => if b then 0 else 1) = dotOn false := by funext b; cases b <;> rfl
  have h₁ : (fun b : Bool => if b then 1 else 0) = dotOn true := by funext b; cases b <;> rfl
  rw [Preadditive.comp_sub, Linear.comp_smul, ofSurface_comp cup_dot_strand, h₀, h₁,
    ofSurface_comp (bowl_cup false), ofSurface_comp (bowl_cup true)]

/-- Exchanging the circles exchanges the dotted discs. -/
theorem dotted_exchange (k : Bool) :
    (dotted k : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) ≫ exchange.toIso.hom =
      dotted !k :=
  (SmoothingIso.ofSurface_carry_refl _ exchange).symm.trans
    (congrArg DisCob.ofCobordism (Quotient.sound (bowls_exchange k)))

/-- **Exchanging the circles turns the curl of the one direction into that of the other**, times
`-ω⁻²`. -/
theorem bowl_twoTerms_exchange :
    (DisCob.ofSurface bowl : (DisCob.of DisorientedSmoothing.empty : DisCob R ω) ⟶ _) ≫
        twoTerms true R ω ≫ exchange.toIso.hom =
      -((ω⁻¹ : Rˣ) : R) ^ 2 • (DisCob.ofSurface bowl ≫ twoTerms false R ω) := by
  have hω : ((ω⁻¹ : Rˣ) : R) ^ 2 * (ω : R) ^ 2 = 1 := by rw [← mul_pow, ω.inv_mul, one_pow]
  rw [← Category.assoc, bowl_twoTerms, bowl_twoTerms, Preadditive.sub_comp, Linear.smul_comp,
    dotted_exchange, dotted_exchange, smul_sub, smul_smul]
  simp only [kinkDotCoeff, if_true, Bool.false_eq_true, if_false, Bool.not_false, Bool.not_true,
    neg_mul, hω, neg_smul, one_smul]
  abel

/-- The morphism of a disc: a surface of one region without seams and dots, of Euler
characteristic one. -/
def IsDisc {S T : DisorientedSmoothing} (f : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) : Prop :=
  ∃ Z : DisorientedSurface S T, IsEmpty Z.Seam ∧ Subsingleton Z.Region ∧
    (∀ r, Z.euler r = 1 ∧ Z.dots r = 0) ∧ f = DisCob.ofSurface Z

/-- A disc under new names is a disc. -/
theorem IsDisc.comp_toIso {S T T' : DisorientedSmoothing}
    {f : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T} (hf : IsDisc f) (σ : SmoothingIso T T') :
    IsDisc (f ≫ σ.toIso.hom) := by
  obtain ⟨Z, hz, hr, h, rfl⟩ := hf
  exact ⟨Z.carry (SmoothingIso.refl S) σ, hz, hr, h, (SmoothingIso.ofSurface_carry_refl Z σ).symm⟩

variable {E F : DisorientedSmoothing} [IsEmpty E.Circle] [IsEmpty E.Source] [IsEmpty E.Sink]

/-- A smoothing without circles and marks is the empty one. -/
def emptyIso : SmoothingIso DisorientedSmoothing.empty E where
  circle := ⟨PEmpty.elim, isEmptyElim, fun c => c.elim, isEmptyElim⟩
  source := ⟨PEmpty.elim, isEmptyElim, fun c => c.elim, isEmptyElim⟩
  sink := ⟨PEmpty.elim, isEmptyElim, fun c => c.elim, isEmptyElim⟩
  interval_source s := s.elim

/-- A disc over a circle is the standard one. -/
theorem IsDisc.eq_bowl {f : (DisCob.of E : DisCob R ω) ⟶ DisCob.of F} (hf : IsDisc f)
    (σ : SmoothingIso one F) :
    f = emptyIso.toIso.inv ≫ DisCob.ofSurface bowl ≫ σ.toIso.hom := by
  obtain ⟨Z, hz, hr, h, rfl⟩ := hf
  let c : ∀ X, BoundaryPiece E F X := fun _ => inr (inl (σ.circle ()))
  have hm : ∀ m : EndMark E F, False := fun m => hz.false (Z.seamOf m)
  refine (congrArg DisCob.ofCobordism (Quotient.sound (?_ :
    Z.IsHomeomorphic (bowl.carry emptyIso σ)))).trans (SmoothingIso.ofSurface_carry _ _ _)
  exact ⟨⟨fun z => (hz.false z).elim, PEmpty.elim, fun z => (hz.false z).elim, fun z => z.elim⟩,
    ⟨fun _ => (), fun _ => Z.regionOf (c _), fun _ => hr.elim _ _, fun _ => rfl⟩,
    fun m => (hm m).elim, fun p => rfl, fun r => (h r).1.symm, fun r => (h r).2.symm⟩

/-- Over the field with seventeen elements, at `ω = 1`, scalars act faithfully on the empty
surface. -/
theorem eq_zero_of_smul_id_empty {c : Seventeen}
    (h : c • 𝟙 (DisCob.of DisorientedSmoothing.empty : DisCob Seventeen 1) = 0) : c = 0 := by
  by_contra hc
  let P := DisorientedSurface.product DisorientedSmoothing.empty
  have hr : IsEmpty P.Region := inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty × Bool))
  have hcomp : IsEmpty P.Component := ⟨Quot.ind hr.false⟩
  have hm : IsEmpty {m : EndMark DisorientedSmoothing.empty DisorientedSmoothing.empty //
      m.isEntry = true} :=
    ⟨fun m => m.1.elim (Sum.elim PEmpty.elim PEmpty.elim) (Sum.elim PEmpty.elim PEmpty.elim)⟩
  have hdeg : P.degree = 0 := by
    rw [DisorientedSurface.degree, DisorientedSurface.eulerChar, finsum_of_isEmpty,
      finsum_of_isEmpty, Nat.card_of_isEmpty]
    rfl
  have hsum : P.gradedSum = 1 := by
    rw [gradedSum, if_pos hdeg, colourSum,
      finsum_eq_single _ isEmptyElim fun s hs => absurd (Subsingleton.elim s _) hs, colourWeight,
      finprod_of_isEmpty]
    rfl
  exact ColourSum.smul_ofSurface_ne_zero P c (by rwa [hsum, mul_one])
    ((congrArg (c • ·) DisCob.ofSurface_product).trans h)

/-- A disc over one circle is not its negative. -/
theorem IsDisc.ne_neg {f : (DisCob.of E : DisCob Seventeen 1) ⟶ DisCob.of F} (hf : IsDisc f)
    (σ : SmoothingIso one F) : f ≠ -f := fun h => by
  have hb : (2 : Seventeen) •
      (DisCob.ofSurface bowl : (DisCob.of _ : DisCob Seventeen 1) ⟶ _) = 0 := by
    have h₂ : (2 : Seventeen) • f = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.1 h
    rw [hf.eq_bowl σ, ← Linear.comp_smul, ← Linear.smul_comp] at h₂
    have h₃ := congrArg (fun x => emptyIso.toIso.hom ≫ x ≫ σ.toIso.inv) h₂
    simpa using h₃
  let _ : Fintype one.Circle := inferInstanceAs (Fintype Unit)
  have : IsEmpty one.Source := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty one.Sink := inferInstanceAs (IsEmpty PEmpty)
  have hc : IsDisc (DisCob.ofSurface (DottedDiscs.cups (S := one)
      (DisCob.dotsOf fun _ => false)) : (DisCob.of _ : DisCob Seventeen 1) ⟶ _) :=
    ⟨_, inferInstanceAs (IsEmpty PEmpty), inferInstanceAs (Subsingleton Unit),
      fun _ => ⟨rfl, rfl⟩, rfl⟩
  have hl := DisCob.linearIndependent_cups (S := one) fun _ => eq_zero_of_smul_id_empty
  refine absurd ((linearIndependent_iff'.1 hl) {fun _ => false} (fun _ => 2) ?_ _
    (Finset.mem_singleton_self _)) (by decide)
  rw [Finset.sum_singleton, hc.eq_bowl (SmoothingIso.refl one), ← Linear.comp_smul,
    ← Linear.smul_comp, hb, Limits.zero_comp, Limits.comp_zero]

end algebra

/-! ### Entries of composites -/

section entries

variable {R : Type} [CommRing R] {ω : Rˣ} {E X X' Y Z : OrientedTangleDiagram []}
  {u : Fin X.numCrossings → Bool} {u' : Fin X'.numCrossings → Bool}
  {k : Fin Y.numCrossings → Bool} {k' : Fin Z.numCrossings → Bool}

/-- The entries of a composite through a diagram of one state. -/
theorem chainEntry_comp_of_unique {β : recordComplex R ω E ⟶ recordComplex R ω X}
    {κ : recordComplex R ω X ⟶ recordComplex R ω Y} (hu : ∀ v, v = u) (s t) :
    chainEntry (β ≫ κ) s t = chainEntry β s u ≫ chainEntry κ u t :=
  (chainEntry_comp_eq_sum β κ s t).trans
    (Fintype.sum_eq_single u fun v hn => absurd (hu v) hn)

/-- Such a composite is not its negative if an entry is not. -/
theorem chainEntry_comp_ne_neg {β : recordComplex R ω E ⟶ recordComplex R ω X}
    {κ : recordComplex R ω X ⟶ recordComplex R ω Y} (hu : ∀ v, v = u)
    {f : stateObject R ω X u ⟶ stateObject R ω Y k} (hκ : chainEntry κ u k = f) {s}
    (h : chainEntry β s u ≫ f ≠ -(chainEntry β s u ≫ f)) :
    chainEntry (β ≫ κ) s k ≠ -chainEntry (β ≫ κ) s k := by
  rwa [chainEntry_comp_of_unique hu, hκ]

/-- Two composites agree up to a factor if they pass through diagrams of one state and the only
nonzero entries of their last maps do. -/
theorem chainEntry_comp_eq_smul {β : recordComplex R ω E ⟶ recordComplex R ω X}
    {κ : recordComplex R ω X ⟶ recordComplex R ω Y} {τ : recordComplex R ω Y ⟶ recordComplex R ω Z}
    {β' : recordComplex R ω E ⟶ recordComplex R ω X'}
    {κ' : recordComplex R ω X' ⟶ recordComplex R ω Z} (hu : ∀ v, v = u) (hu' : ∀ v, v = u')
    {f : stateObject R ω X u ⟶ stateObject R ω Y k} (hκ : ∀ t, chainEntry κ u t = single f u t)
    {f' : stateObject R ω X' u' ⟶ stateObject R ω Z k'}
    (hκ' : ∀ t, chainEntry κ' u' t = single f' u' t)
    {g : stateObject R ω Y k ⟶ stateObject R ω Z k'} (hτ : ∀ t, chainEntry τ k t = single g k t)
    {c : R} {s} (h : (chainEntry β s u ≫ f) ≫ g = c • (chainEntry β' s u' ≫ f')) (t) :
    chainEntry ((β ≫ κ) ≫ τ) s t = c • chainEntry (β' ≫ κ') s t := by
  have hk : chainEntry ((β ≫ κ) ≫ τ) s t = chainEntry (β ≫ κ) s k ≫ chainEntry τ k t :=
    (chainEntry_comp_eq_sum (β ≫ κ) τ s t).trans (Fintype.sum_eq_single k fun v hn => by
      rw [chainEntry_comp_of_unique hu, hκ, single_of_not fun h => hn h.2.symm, Limits.comp_zero,
        Limits.zero_comp])
  rw [hk, chainEntry_comp_of_unique hu, chainEntry_comp_of_unique hu', hκ, hκ', hτ, single_self]
  by_cases ht : k' = t
  · subst ht
    rw [single_self, single_self, h]
  · rw [single_of_not fun h => ht h.2, single_of_not fun h => ht h.2, Limits.comp_zero,
      Limits.comp_zero, smul_zero]

/-- A disc over a diagram without crossings stays one when the diagram is renumbered. -/
theorem isDisc_comp_relabel [IsEmpty (Fin X.numCrossings)]
    {e : Fin X.numCrossings ≃ Fin Y.numCrossings} {r π} (h : X.IsRelabelling Y e r π)
    {β : recordComplex R ω E ⟶ recordComplex R ω X} {τ : recordComplex R ω X ⟶ recordComplex R ω Y}
    {s} (hβ : ∀ v, IsDisc (chainEntry β s v))
    (hτ : ∀ s t, IsRelabelEntry e r π s t (chainEntry τ s t)) (t) :
    IsDisc (chainEntry (β ≫ τ) s t) := by
  let v₀ : Fin X.numCrossings → Bool := fun c => isEmptyElim c
  obtain rfl : (relabelRenaming h).state v₀ = t :=
    funext fun c => isEmptyElim (α := Fin X.numCrossings) (e.symm c)
  rw [chainEntry_comp_of_unique (u := v₀) fun v => funext fun c => isEmptyElim c,
    chainEntry_relabel_of_subsingleton h hτ, single_self]
  exact (hβ _).comp_toIso _

/-- Homotopic chain maps from a complex in degree zero to one in degrees from zero on are equal. -/
theorem eq_of_homotopy_of_nonneg (hE : ∀ s, E.toCode.1.stateHeight E.toCode.2 s = 0)
    (hY : ∀ t, 0 ≤ Y.toCode.1.stateHeight Y.toCode.2 t)
    {φ ψ : recordComplex R ω E ⟶ recordComplex R ω Y} (H : Homotopy φ ψ) : φ = ψ := by
  ext i : 1
  have hk := H.comm i
  rw [dNext_eq H.hom (show (ComplexShape.up ℤ).Rel i (i + 1) from rfl),
    prevD_eq H.hom (show (ComplexShape.up ℤ).Rel (i - 1) i from sub_add_cancel i 1)] at hk
  have h₁ : (recordComplex R ω E).d i (i + 1) = 0 := funext fun s => funext fun t =>
    absurd ((hE t.1).symm.trans t.2) (by have := (hE s.1).symm.trans s.2; omega)
  have h₂ : H.hom i (i - 1) = 0 := funext fun s => funext fun t =>
    absurd (t.2 ▸ hY t.1) (by have := (hE s.1).symm.trans s.2; omega)
  rwa [h₁, h₂, Limits.zero_comp, Limits.zero_comp, zero_add, zero_add] at hk

/-- The entry of a chain map between the complexes of two codes. -/
def codeEntry {c c' : (D : Diagram.PD) × D.Orientation}
    (φ : (c.1.disorientedComplex c.2 R ω).1 ⟶ (c'.1.disorientedComplex c'.2 R ω).1)
    (s : c.1.State) (t : c'.1.State) :
    (DisCob.of (c.1.disorientedSmoothing c.2 s) : DisCob R ω) ⟶
      DisCob.of (c'.1.disorientedSmoothing c'.2 t) :=
  if h : c'.1.stateHeight c'.2 t = c.1.stateHeight c.2 s then φ.f _ ⟨s, rfl⟩ ⟨t, h⟩ else 0

end entries

/-! ### The curl in any planar arc diagram that closes it up -/

section frames

variable {R : Type} [CommRing R] {ω : Rˣ} {a : Bool} {m n : ℕ}

/-- The regions of a planar arc diagram with the arcs of `loop`. -/
abbrev LoopRegions (a : Bool) : Type := ArcRegions (ss := Fin.elim0) (s₀ := [a, !a]) (loop a).1.1

/-- The closed strand. -/
abbrev straight (x : LoopRegions a)
    (J : x.code.PieceRegion (withActive (strand a) noPieces) → Fin m)
    (hJ : x.code.IsRegionGluing (withActive (strand a) noPieces) J) : OrientedTangleDiagram [] :=
  x.code.composite (withActive (strand a) noPieces) J (loopStrand a).seam hJ

/-- The closed strand with a positive curl. -/
abbrev curled (x : LoopRegions a)
    (K : x.code.PieceRegion (withActive (kink false a) noPieces) → Fin n)
    (hK : x.code.IsRegionGluing (withActive (kink false a) noPieces) K) :
    OrientedTangleDiagram [] :=
  x.code.composite (withActive (kink false a) noPieces) K (loopKink false a).seam hK

section add

variable {x : LoopRegions a} {J : x.code.PieceRegion (withActive (strand a) noPieces) → Fin m}
  {hJ : x.code.IsRegionGluing (withActive (strand a) noPieces) J}
  {K : x.code.PieceRegion (withActive (kink false a) noPieces) → Fin n}
  {hK : x.code.IsRegionGluing (withActive (kink false a) noPieces) K}
  {κ : recordComplex R ω (straight x J hJ) ⟶ recordComplex R ω (curled x K hK)}

/-- The entries of the addition of the curl, read between the diagrams of `loop`. -/
theorem chainEntry_add_loop (hκ : IsKinkMap (D := x.code) (T := noPieces) false a κ) (t) :
    chainEntry (X := strandFrame a) (Y := PositiveCurl.kinkFrame a) κ (flatState a) t =
      single (addEntry a R ω) (flatState a) t :=
  chainEntry_of_isKinkMap a ((isKinkMap_iff_of_arcs noPieces false a x
    ⟨(loop a).1.2, (loop a).2⟩ κ (hJ' := (loopStrand a).isRegionGluing)
    (hK' := (loopKink false a).isRegionGluing)).1 hκ) (flatState a) t

/-- The complexes and their entries do not depend on the regions. -/
theorem codeEntry_eq (t) :
    codeEntry (c := (straight x J hJ).toCode) (c' := (curled x K hK).toCode) κ (flatState a) t =
      codeEntry (c := (strandFrame a).toCode) (c' := (PositiveCurl.kinkFrame a).toCode) κ
        (flatState a) t := rfl

/-- **The entries of the addition of the curl**, whatever the regions. -/
theorem chainEntry_add (hκ : IsKinkMap (D := x.code) (T := noPieces) false a κ) (t) :
    chainEntry κ (flatState a) t = single (X := straight x J hJ) (Y := curled x K hK)
      (a₀ := flatState a) (b₀ := curlState a false) (addEntry a R ω) (flatState a) t := by
  have h := chainEntry_add_loop hκ t
  have h' := (codeEntry_eq (κ := κ) t).trans h
  exact h'

/-- A curl can be added, whatever the regions. -/
theorem exists_isKinkMap_add (R : Type) [CommRing R] (ω : Rˣ) (x : LoopRegions a)
    (J : x.code.PieceRegion (withActive (strand a) noPieces) → Fin m)
    (hJ : x.code.IsRegionGluing (withActive (strand a) noPieces) J)
    (K : x.code.PieceRegion (withActive (kink false a) noPieces) → Fin n)
    (hK : x.code.IsRegionGluing (withActive (kink false a) noPieces) K) :
    ∃ κ : recordComplex R ω (straight x J hJ) ⟶ recordComplex R ω (curled x K hK),
      IsKinkMap (D := x.code) (T := noPieces) false a κ := by
  obtain ⟨e, he⟩ := exists_isKinkMap a R ω
  let φ : recordComplex R ω (straight x J hJ) ⟶ recordComplex R ω (curled x K hK) := e.hom
  have h := (isKinkMap_iff_of_arcs noPieces false a x ⟨(loop a).1.2, (loop a).2⟩ φ
    (hJ' := (loopStrand a).isRegionGluing) (hK' := (loopKink false a).isRegionGluing)).2 he
  exact ⟨φ, h⟩

variable {E : OrientedTangleDiagram []} {s : Fin E.numCrossings → Bool}
  [IsEmpty (E.toCode.1.disorientedSmoothing E.toCode.2 s).Circle]
  [IsEmpty (E.toCode.1.disorientedSmoothing E.toCode.2 s).Source]
  [IsEmpty (E.toCode.1.disorientedSmoothing E.toCode.2 s).Sink]

/-- Over the field with seventeen elements, at `ω = 1`, a disc with a curl is not its negative. -/
theorem disc_comp_addEntry_ne_neg
    {f : stateObject Seventeen 1 E s ⟶ stateObject Seventeen 1 (strandFrame a) (flatState a)}
    (hf : IsDisc f) : f ≫ addEntry a Seventeen 1 ≠ -(f ≫ addEntry a Seventeen 1) := fun h => by
  obtain ⟨G, -, hG, -⟩ := exists_components a Seventeen 1
  refine hf.ne_neg (strandIso a) ?_
  have h' := congrArg (· ≫ G) h
  simpa only [Preadditive.neg_comp, Category.assoc, hG, Category.comp_id] using h'

/-- The same for the maps. -/
theorem chainEntry_add_ne_neg
    {β : recordComplex Seventeen 1 E ⟶ recordComplex Seventeen 1 (straight x J hJ)}
    {κ : recordComplex Seventeen 1 (straight x J hJ) ⟶ recordComplex Seventeen 1 (curled x K hK)}
    (hβ : ∀ u, IsDisc (chainEntry β s u))
    (hκ : IsKinkMap (D := x.code) (T := noPieces) false a κ) :
    chainEntry (β ≫ κ) s (curlState a false) ≠ -chainEntry (β ≫ κ) s (curlState a false) := by
  have ha := (chainEntry_add hκ (curlState a false)).trans (single_self _)
  exact chainEntry_comp_ne_neg (X := straight x J hJ) (Y := curled x K hK) (eq_flatState a) ha
    (disc_comp_addEntry_ne_neg (hβ (flatState a)))

end add

section turn

variable {y : LoopRegions true} {z : LoopRegions false} {l l' : ℕ}
  {J : y.code.PieceRegion (withActive (strand true) noPieces) → Fin l}
  {hJ : y.code.IsRegionGluing (withActive (strand true) noPieces) J}
  {K : y.code.PieceRegion (withActive (kink false true) noPieces) → Fin m}
  {hK : y.code.IsRegionGluing (withActive (kink false true) noPieces) K}
  {J' : z.code.PieceRegion (withActive (strand false) noPieces) → Fin l'}
  {hJ' : z.code.IsRegionGluing (withActive (strand false) noPieces) J'}
  {K' : z.code.PieceRegion (withActive (kink false false) noPieces) → Fin n}
  {hK' : z.code.IsRegionGluing (withActive (kink false false) noPieces) K'} {e π}
  (h : (curled y K hK).IsRelabelling (curled z K' hK') e (fun _ => 2) π)

/-- A half turn of the darts of the figure eight exchanges its two circles. -/
theorem dartCircle_turn : ∀ b : Bool,
    (kinkCode false).dartCircle (curlState false false)
        (curlDart false ((if b then 0 else 1) + 2)) =
      (kinkCode false).dartCircle (curlState false false)
        (curlDart false (if !b then 0 else 1)) := by
  decide +kernel

/-- **The half turn of the figure eight exchanges its lobes.** -/
theorem splitIso_turn :
    (splitIso true).trans ((relabelRenaming h).smoothingIso (curlState true false)) =
      exchange.trans (splitIso false) := by
  have := curlCrossing_subsingleton false
  have hd : ∀ i : ZMod 4,
      ((relabelRenaming h).dart (curlDart true i) : (kinkCode false).Dart) =
        curlDart false (i + 2) := fun i =>
    Prod.ext (Subsingleton.elim (α := Fin (PositiveCurl.kinkFrame false).numCrossings) _ _) rfl
  refine SmoothingIso.ext' (Equiv.ext fun (b : Bool) => Subtype.ext ?_)
    (Equiv.ext fun s => s.elim) (Equiv.ext fun s => s.elim)
  refine ((relabelRenaming h).circleMap_dartCircle (curlState true false)
    (curlDart true (if b then 0 else 1))).trans ?_
  exact (congrArg ((kinkCode false).dartCircle (curlState false false)) (hd _)).trans
    (dartCircle_turn b)

variable {E : OrientedTangleDiagram []} {s : Fin E.numCrossings → Bool}
  [IsEmpty (E.toCode.1.disorientedSmoothing E.toCode.2 s).Circle]
  [IsEmpty (E.toCode.1.disorientedSmoothing E.toCode.2 s).Source]
  [IsEmpty (E.toCode.1.disorientedSmoothing E.toCode.2 s).Sink]

/-- A disc over the circle that gets a curl. -/
theorem disc_comp_addEntry (a : Bool)
    {f : stateObject R ω E s ⟶ stateObject R ω (strandFrame a) (flatState a)} (hf : IsDisc f) :
    f ≫ addEntry a R ω = emptyIso.toIso.inv ≫ (DisCob.ofSurface bowl ≫ twoTerms a R ω) ≫
      (splitIso a).toIso.hom := by
  rw [hf.eq_bowl (strandIso a)]
  simp only [addEntry, Category.assoc, Iso.hom_inv_id_assoc]

/-- The two ways to the figure eight, on entries. -/
theorem disc_comp_turn
    {f : stateObject R ω E s ⟶ stateObject R ω (strandFrame true) (flatState true)}
    {f' : stateObject R ω E s ⟶ stateObject R ω (strandFrame false) (flatState false)}
    (hf : IsDisc f) (hf' : IsDisc f') :
    (f ≫ addEntry true R ω) ≫
        ((relabelRenaming h).smoothingIso (curlState true false)).toIso.hom =
      -((ω⁻¹ : Rˣ) : R) ^ 2 • (f' ≫ addEntry false R ω) := by
  have hs : (splitIso true).toIso.hom ≫
      ((relabelRenaming h).smoothingIso (curlState true false)).toIso.hom =
        (exchange.toIso.hom ≫ (splitIso false).toIso.hom : (DisCob.of two : DisCob R ω) ⟶ _) :=
    (SmoothingIso.toIso_trans_hom _ _).symm.trans
      ((congrArg (fun σ => SmoothingIso.toIso σ |>.hom) (splitIso_turn h)).trans
        (SmoothingIso.toIso_trans_hom _ _))
  rw [disc_comp_addEntry true hf, disc_comp_addEntry false hf', Category.assoc, Category.assoc, hs,
    ← Linear.comp_smul, ← Linear.smul_comp, ← bowl_twoTerms_exchange]
  simp only [Category.assoc]

include h in
/-- **Movie move 12**: a circle that is born and gets a positive curl, turned by a half turn, is the
circle of the other direction that is born and gets a positive curl, up to the factor `-ω⁻²`. -/
theorem chainEntry_turn_eq_smul {β : recordComplex R ω E ⟶ recordComplex R ω (straight y J hJ)}
    {κ : recordComplex R ω (straight y J hJ) ⟶ recordComplex R ω (curled y K hK)}
    {τ : recordComplex R ω (curled y K hK) ⟶ recordComplex R ω (curled z K' hK')}
    {β' : recordComplex R ω E ⟶ recordComplex R ω (straight z J' hJ')}
    {κ' : recordComplex R ω (straight z J' hJ') ⟶ recordComplex R ω (curled z K' hK')}
    (hβ : ∀ u, IsDisc (chainEntry β s u)) (hβ' : ∀ u, IsDisc (chainEntry β' s u))
    (hκ : IsKinkMap (D := y.code) (T := noPieces) false true κ)
    (hκ' : IsKinkMap (D := z.code) (T := noPieces) false false κ')
    (hτ : ∀ s t, IsRelabelEntry e (fun _ => 2) π s t (chainEntry τ s t)) (t) :
    chainEntry ((β ≫ κ) ≫ τ) s t = -((ω⁻¹ : Rˣ) : R) ^ 2 • chainEntry (β' ≫ κ') s t := by
  have : Subsingleton (Fin (curled y K hK).numCrossings) := curlCrossing_subsingleton true
  have ht := chainEntry_relabel_of_subsingleton h hτ (curlState true false)
  exact chainEntry_comp_eq_smul (X := straight y J hJ) (X' := straight z J' hJ')
    (Y := curled y K hK) (Z := curled z K' hK') (k := curlState true false)
    (k' := curlState false false) (eq_flatState true) (eq_flatState false) (chainEntry_add hκ)
    (chainEntry_add hκ') ht (disc_comp_turn h (hβ (flatState true)) (hβ' (flatState false))) t

end turn

end frames

/-! ### The diagrams -/

/-- The regions around a strand that is closed up by an arc on its other side. -/
def outerRegions (a : Bool) : LoopRegions a :=
  ⟨⟨2, ⟨(aroundRegion (s₀ := [a, !a]) ![0, 1], fun c => c.elim 1 fun _ => 0, Fin.elim0), by
      unfold BarNatan.ArcDiagram.IsRegions; cases a <;> decide +kernel⟩⟩,
    ⟨fun l => l.elim0, fun l => l.elim0, (loop a).2.2.2⟩⟩

/-- A strand closed up by an arc: a circle. -/
abbrev closedStrand (a : Bool) : OrientedTangleDiagram [] :=
  straight (m := 2) (outerRegions a) (soloRegion _ (strand a) ![0, 1] ![1, 0])
    (by unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> decide +kernel)

/-- A strand with a positive curl closed up by an arc: a figure eight. -/
abbrev figureEight (a : Bool) : OrientedTangleDiagram [] :=
  curled (n := 3) (outerRegions a) (soloRegion _ (kink false a) ![0, 1] ![1, 0, 2])
    (by unfold OrientedPlanarArcCode.IsRegionGluing; cases a <;> decide +kernel)

/-- The circle is the closed strand. -/
theorem isRelabelling_circle (a : Bool) : (islandCircle a).frame.IsRelabelling (closedStrand a)
    (viaPerm 0 (by cases a <;> decide +kernel) (by cases a <;> decide +kernel) 1) (fun _ => 0)
    (viaPerm 1 (by cases a <;> decide +kernel) (by cases a <;> decide +kernel) 1) :=
  ⟨by cases a <;> decide +kernel, by cases a <;> decide +kernel, by cases a <;> decide +kernel,
    viaPerm 2 rfl rfl (Equiv.swap 0 1), by cases a <;> decide +kernel,
    by cases a <;> decide +kernel, by cases a <;> decide +kernel, by cases a <;> decide +kernel⟩

/-- A half turn takes the figure eight of the one direction to that of the other. -/
theorem isRelabelling_turn : (figureEight true).IsRelabelling (figureEight false)
    (viaPerm 1 (by decide +kernel) (by decide +kernel) 1) (fun _ => 2)
    (viaPerm 0 (by decide +kernel) (by decide +kernel) 1) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, viaPerm 3 rfl rfl (Equiv.swap 0 2),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end FigureEight

end ClarkMorrisonWalker
