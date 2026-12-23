/-
Cobordisms between families of circles as surfaces without seams.
-/
import Canon.BarNatan.DottedCobordism
import Canon.Lemmas.BarNatan.CompAssoc
import Canon.Lemmas.BarNatan.CompId
import Canon.Lemmas.BarNatan.DottedComp
import Canon.Lemmas.ClarkMorrisonWalker.RegionCutting
import Mathlib.Data.Multiset.Fintype

/-!
# Cobordisms between circles as surfaces without seams

A dotted cobordism between smoothings without boundary points is an abstract surface between two
families of circles.  It is read here as a disoriented surface without seams: a region for each of
its components, with the same genus and the same dots.  The product cobordism gives the product
surface, and a cobordism placed atop another gives the glued surface.

## Main definitions

* `Export.LinkHom.seamlessSurface C`: the surface without seams of a dotted cobordism.

## Main results

* `Export.LinkHom.isHomeomorphic_seamlessSurface`: a surface without seams is that of a dotted
  cobordism when the components, the Euler characteristics and the dots agree.
* `Export.LinkHom.isHomeomorphic_seamlessSurface_id`, `isHomeomorphic_seamlessSurface_comp`.
-/

noncomputable section

open scoped Classical

namespace Export.LinkHom

open BarNatan ClarkMorrisonWalker DisorientedSurface Sum

/-- The circles of a smoothing without boundary points, as a disoriented smoothing. -/
abbrev circles (O : Smoothing 0) : DisorientedSmoothing :=
  DisorientedSmoothing.ofCircles O.Loop

variable {O O' O'' : Smoothing 0}

instance isEmpty_mark_circles (O : Smoothing 0) : IsEmpty (circles O).Mark :=
  inferInstanceAs (IsEmpty (PEmpty ⊕ PEmpty))

/-- The port at a piece of boundary of a surface without seams between circles. -/
def piecePort {Z : Type} [IsEmpty Z] :
    BoundaryPiece (circles O) (circles O') Z → Port O O' :=
  Sum.elim (fun l => inr (inl l)) (Sum.elim (fun l => inr (inr l)) fun z => isEmptyElim z.1)

/-- The piece of boundary at a port. -/
def portPiece (Z : Type) : Port O O' → BoundaryPiece (circles O) (circles O') Z :=
  Sum.elim Fin.elim0 (Sum.elim inl fun l => inr (inl l))

/-- The piece at the port of a piece. -/
theorem portPiece_piecePort {Z : Type} [IsEmpty Z]
    (p : BoundaryPiece (circles O) (circles O') Z) : portPiece Z (piecePort p) = p := by
  rcases p with l | l | ⟨z, i⟩
  exacts [rfl, rfl, isEmptyElim z]

/-- The port of the piece at a port. -/
theorem piecePort_portPiece {Z : Type} [IsEmpty Z] (x : Port O O') :
    piecePort (portPiece Z x) = x := by
  rcases x with i | l | l
  exacts [i.elim0, rfl, rfl]

/-- Without boundary points a component weighs two less twice its genus and its circles. -/
theorem partWeight_eq (g : ℕ) (K : Finset (Port O O')) :
    partWeight O O' g K = 2 - 2 * g - K.card := by
  have h : (Finset.univ.filter fun l : O.Loop ⊕ O'.Loop => inr l ∈ K).card = K.card := by
    refine Finset.card_bij (fun l _ => inr l) (fun l hl => (Finset.mem_filter.1 hl).2)
      (fun a _ b _ e => inr_injective e) fun x hx => ?_
    rcases x with i | l
    exacts [i.elim0, ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩]
  unfold partWeight circleCount pointCount
  rw [h, Finset.eq_empty_of_isEmpty (Finset.univ.filter fun i : Fin 0 => inl i ∈ K)]
  simp

/-- The Euler characteristic of a component, here its weight, there being no boundary points. -/
def componentEuler (C : DottedCobordism O O') : Quotient C.rel → ℤ :=
  Quotient.lift C.toCobordism.weight fun _ _ h => C.toCobordism.weight_congr h

/-- The dots on the component of a port. -/
def componentDots (C : DottedCobordism O O') : Quotient C.rel → ℕ :=
  Quotient.lift C.dots C.dots_congr

/-- **The surface without seams of a dotted cobordism** between smoothings without boundary
points: a region for each component, with its genus and its dots. -/
@[implicit_reducible]
def seamlessSurface (C : DottedCobordism O O') : DisorientedSurface (circles O) (circles O') where
  Seam := PEmpty
  Region := Quotient C.rel ⊕ C.closed.ToType
  seamOf := isEmptyElim
  regionOf p := inl (Quotient.mk _ (piecePort p))
  regionOf_step := by
    rintro p q (⟨x, -, -⟩ | ⟨x, -, -⟩) <;> exact x.1.elim
  euler := Sum.elim (componentEuler C) fun c => 2 - 2 * (c.1.1 : ℤ)
  dots := Sum.elim (componentDots C) fun c => c.1.2
  seam_ends z := z.elim
  exists_genus := by
    rintro (q | c)
    · induction q using Quotient.inductionOn with
      | _ x =>
        refine ⟨C.genus x, ?_⟩
        show C.toCobordism.weight x = _
        let e : {p : BoundaryPiece (circles O) (circles O') PEmpty //
            (inl (Quotient.mk C.rel (piecePort p)) : Quotient C.rel ⊕ C.closed.ToType) =
              inl (Quotient.mk _ x)} ≃ {y // y ∈ C.toCobordism.cls x} :=
          { toFun := fun p => ⟨piecePort p.1, C.toCobordism.mem_cls.2
              (C.rel.symm (Quotient.exact (inl_injective p.2)))⟩
            invFun := fun y => ⟨portPiece PEmpty y.1, congrArg inl (Quotient.sound (by
              rw [piecePort_portPiece]
              exact C.rel.symm (C.toCobordism.mem_cls.1 y.2)))⟩
            left_inv := fun p => Subtype.ext (portPiece_piecePort p.1)
            right_inv := fun y => Subtype.ext (piecePort_portPiece y.1) }
        rw [natCard_boundaryCurve_of_isEmpty, Nat.card_congr e, Nat.card_eq_fintype_card,
          Fintype.card_coe]
        exact partWeight_eq _ _
    · refine ⟨c.1.1, ?_⟩
      show 2 - 2 * (c.1.1 : ℤ) = _
      rw [natCard_boundaryCurve_of_isEmpty, Nat.card_eq_zero.2 (.inl ⟨fun p => inl_ne_inr p.2⟩),
        Nat.cast_zero, sub_zero]

instance isEmpty_seam_seamlessSurface (C : DottedCobordism O O') :
    IsEmpty (seamlessSurface C).Seam :=
  inferInstanceAs (IsEmpty PEmpty)

/-- The region at a port of a surface between circles. -/
def portRegion (Y : DisorientedSurface (circles O) (circles O')) (x : Port O O') : Y.Region :=
  Y.regionOf (portPiece Y.Seam x)

/-- The region at a port of the surface of a cobordism is its component. -/
theorem portRegion_seamlessSurface (C : DottedCobordism O O') (x : Port O O') :
    portRegion (seamlessSurface C) x = inl (Quotient.mk _ x) :=
  congrArg (fun y => inl (Quotient.mk _ y)) (piecePort_portPiece x)

/-- Two families with the same values up to order differ by a bijection. -/
theorem exists_equiv_of_map_eq {A B β : Type} [Fintype A] [Fintype B] (f : A → β) (g : B → β)
    (h : (Finset.univ : Finset A).val.map f = (Finset.univ : Finset B).val.map g) :
    ∃ e : A ≃ B, ∀ a, g (e a) = f a := by
  have hc : ∀ b, Fintype.card {a // f a = b} = Fintype.card {a // g a = b} := fun b => by
    have := congrArg (Multiset.count b) h
    rw [Multiset.count_map, Multiset.count_map] at this
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa [Finset.card_def, eq_comm] using this
  exact ⟨Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (hc b),
    Equiv.ofFiberEquiv_map _⟩

/-- **A surface without seams is that of a dotted cobordism** when two ports are in one region
exactly when they are on one component, the regions at the ports have the Euler characteristics
and dots of the components, and the other regions those of the closed components. -/
theorem isHomeomorphic_seamlessSurface (C : DottedCobordism O O')
    (Y : DisorientedSurface (circles O) (circles O')) [IsEmpty Y.Seam] {F : Type} [Fintype F]
    (free : F → Y.Region) (hinj : Function.Injective free)
    (hfree : ∀ a x, portRegion Y x ≠ free a)
    (hcover : ∀ r, (∃ x, portRegion Y x = r) ∨ ∃ a, free a = r)
    (hrel : ∀ x y, portRegion Y x = portRegion Y y ↔ C.rel.r x y)
    (heuler : ∀ x, Y.euler (portRegion Y x) = C.toCobordism.weight x)
    (hdots : ∀ x, Y.dots (portRegion Y x) = C.dots x)
    (hclosed : (Finset.univ : Finset F).val.map (fun a => (Y.euler (free a), Y.dots (free a))) =
      C.closed.map fun c => (2 - 2 * (c.1 : ℤ), c.2)) :
    Y.IsHomeomorphic (seamlessSurface C) := by
  obtain ⟨e, he⟩ := exists_equiv_of_map_eq
    (fun c : C.closed.ToType => ((2 - 2 * (c.1.1 : ℤ), c.1.2) : ℤ × ℕ))
    (fun a : F => (Y.euler (free a), Y.dots (free a)))
    (by rw [hclosed]; exact Multiset.map_univ (m := C.closed) fun c => (2 - 2 * (c.1 : ℤ), c.2))
  let Ψ : (seamlessSurface C).Region → Y.Region :=
    Sum.elim (Quotient.lift (portRegion Y) fun x y h => (hrel x y).2 h) fun c => free (e c)
  have hΨ : Function.Bijective Ψ := by
    refine ⟨?_, fun r => ?_⟩
    · rintro (q | c) (q' | c')
      · induction q using Quotient.inductionOn with
        | _ x =>
          induction q' using Quotient.inductionOn with
          | _ y => exact fun h => congrArg inl (Quotient.sound ((hrel x y).1 h))
      · induction q using Quotient.inductionOn with
        | _ x => exact fun h => absurd h (hfree _ x)
      · induction q' using Quotient.inductionOn with
        | _ x => exact fun h => absurd h.symm (hfree _ x)
      · exact fun h => congrArg inr (e.injective (hinj h))
    · rcases hcover r with ⟨x, rfl⟩ | ⟨a, rfl⟩
      · exact ⟨inl (Quotient.mk _ x), rfl⟩
      · exact ⟨inr (e.symm a), congrArg free (e.apply_symm_apply a)⟩
  refine IsHomeomorphic.symm ?_
  refine ⟨Equiv.equivOfIsEmpty _ _, Equiv.ofBijective Ψ hΨ, fun m => isEmptyElim m,
    fun p => ?_, ?_, ?_⟩
  · rcases p with l | l | ⟨z, i⟩
    exacts [rfl, rfl, isEmptyElim z]
  · rintro (q | c)
    · induction q using Quotient.inductionOn with
      | _ x => exact heuler x
    · exact congrArg Prod.fst (he c)
  · rintro (q | c)
    · induction q using Quotient.inductionOn with
      | _ x => exact hdots x
    · exact congrArg Prod.snd (he c)

/-- **The product cobordism gives the product surface.** -/
theorem isHomeomorphic_seamlessSurface_id (O : Smoothing 0) :
    (DisorientedSurface.product (circles O)).IsHomeomorphic
      (seamlessSurface (DottedCobordism.id O)) := by
  have : IsEmpty (DisorientedSurface.product (circles O)).Seam :=
    inferInstanceAs (IsEmpty (circles O).Mark)
  have hp : ∀ x : Port O O, ∃ l : O.Loop, Cobordism.idLabel O x = inr (inl l) ∧
      portRegion (DisorientedSurface.product (circles O)) x = inl l := by
    rintro (i | l | l)
    exacts [i.elim0, ⟨l, rfl, rfl⟩, ⟨l, rfl, rfl⟩]
  refine isHomeomorphic_seamlessSurface _ _ (F := PEmpty) PEmpty.elim (fun a => a.elim)
    (fun a => a.elim) ?_ (fun x y => ?_) (fun x => ?_) (fun x => rfl) rfl
  · rintro (l | ⟨s, -⟩)
    exacts [.inl ⟨inr (inl l), rfl⟩, s.elim]
  · obtain ⟨l, hl, hl'⟩ := hp x
    obtain ⟨l₂, hl₂, hl₂'⟩ := hp y
    show _ ↔ Cobordism.idLabel O x = Cobordism.idLabel O y
    rw [hl', hl₂', hl, hl₂]
    exact ⟨fun h => congrArg (fun a => inr (inl a)) (inl_injective h),
      fun h => congrArg inl (inl_injective (inr_injective h))⟩
  · obtain ⟨l, -, hl'⟩ := hp x
    rw [hl']
    exact (Cobordism.weight_id O x).symm

/-- A sum over the classes inside a set is a sum over the components met by it. -/
theorem sum_ite_quotient {M : Type} [AddCommMonoid M] (C : Cobordism O O')
    (P : Quotient C.rel → Prop) [DecidablePred P] (w : Quotient C.rel → M)
    (F : Finset (Port O O') → M)
    (hF : ∀ x, F (C.cls x) = w (Quotient.mk _ x)) :
    ∑ q, (if P q then w q else 0) =
      ∑ r ∈ (Finset.univ.filter fun x => P (Quotient.mk _ x)).image C.cls, F r := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun q _ => C.cls q.out) (fun q hq => ?_) (fun q _ q' _ h => ?_)
    (fun r hr => ?_) fun q _ => ?_
  · refine Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    rw [Quotient.out_eq]
    exact (Finset.mem_filter.1 hq).2
  · rw [← q.out_eq, ← q'.out_eq]
    exact Quotient.sound (C.mem_cls.1 (h ▸ C.mem_cls.2 (C.rel.refl _)))
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hr
    exact ⟨Quotient.mk _ x, Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩,
      C.cls_eq_of_rel (Quotient.mk_out x)⟩
  · rw [hF, Quotient.out_eq]

section comp

variable (C : DottedCobordism O O') (C' : DottedCobordism O' O'')

/-- The glued component, or the closed component, in which a region of two surfaces lies. -/
def gluedPart : (seamlessSurface C).Region ⊕ (seamlessSurface C').Region →
    Quotient (C.toCobordism.glue C'.toCobordism) ⊕ (C.closed.ToType ⊕ C'.closed.ToType) :=
  Sum.elim
    (Sum.elim (fun q => inl (Quotient.map (Cobordism.lowPort O'')
      (fun _ _ h => C.toCobordism.glue_lowPort C'.toCobordism h) q)) fun c => inr (inl c))
    (Sum.elim (fun q => inl (Quotient.map (Cobordism.upPort O)
      (fun _ _ h => C.toCobordism.glue_upPort C'.toCobordism h) q)) fun c => inr (inr c))

/-- A region of the two surfaces at a port of the stack. -/
def midRegion : Cobordism.Mid O O' O'' → (seamlessSurface C).Region ⊕ (seamlessSurface C').Region
  | inl i => i.elim0
  | inr (inl l) => inl (inl (Quotient.mk C.rel (inr (inl l))))
  | inr (inr (inl l)) => inl (inl (Quotient.mk C.rel (inr (inr l))))
  | inr (inr (inr l)) => inr (inl (Quotient.mk C'.rel (inr (inr l))))

/-- The region at a lower port of the stack. -/
theorem mk_midRegion_lowPort (p : Port O O') :
    Quot.mk ((seamlessSurface C).RegionJoined (seamlessSurface C'))
      (midRegion C C' (Cobordism.lowPort O'' p)) =
      Quot.mk _ (inl (inl (Quotient.mk C.rel p))) := by
  rcases p with i | l | l
  exacts [i.elim0, rfl, rfl]

/-- The region at an upper port of the stack. -/
theorem mk_midRegion_upPort (p : Port O' O'') :
    Quot.mk ((seamlessSurface C).RegionJoined (seamlessSurface C'))
      (midRegion C C' (Cobordism.upPort O p)) =
      Quot.mk _ (inr (inl (Quotient.mk C'.rel p))) := by
  rcases p with i | l | l
  exacts [i.elim0, Quot.sound (.inl ⟨l, rfl, rfl⟩), rfl]

/-- Two regions are glued exactly when they lie in one glued component. -/
theorem mk_eq_mk_iff (a b : (seamlessSurface C).Region ⊕ (seamlessSurface C').Region) :
    Quot.mk ((seamlessSurface C).RegionJoined (seamlessSurface C')) a = Quot.mk _ b ↔
      gluedPart C C' a = gluedPart C C' b := by
  have hresp : ∀ a b, (seamlessSurface C).RegionJoined (seamlessSurface C') a b →
      gluedPart C C' a = gluedPart C C' b := by
    rintro _ _ (⟨l, rfl, rfl⟩ | ⟨m, -⟩)
    exacts [rfl, isEmptyElim m]
  let back : Quotient (C.toCobordism.glue C'.toCobordism) ⊕
      (C.closed.ToType ⊕ C'.closed.ToType) →
      Quot ((seamlessSurface C).RegionJoined (seamlessSurface C')) :=
    Sum.elim
      (Quotient.lift (fun z => Quot.mk _ (midRegion C C' z)) fun x y h => by
        induction h with
        | rel x y h =>
          rcases h with ⟨p, hp, q, hq, hpq⟩ | ⟨p, hp, q, hq, hpq⟩
          · rw [Cobordism.eq_lowPort_of_mem_asLow hp, Cobordism.eq_lowPort_of_mem_asLow hq,
              mk_midRegion_lowPort, mk_midRegion_lowPort,
              show Quotient.mk C.rel p = Quotient.mk C.rel q from Quotient.sound hpq]
          · rw [Cobordism.eq_upPort_of_mem_asUp hp, Cobordism.eq_upPort_of_mem_asUp hq,
              mk_midRegion_upPort, mk_midRegion_upPort,
              show Quotient.mk C'.rel p = Quotient.mk C'.rel q from Quotient.sound hpq]
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih')
      (Sum.elim (fun c => Quot.mk _ (inl (inr c))) fun c => Quot.mk _ (inr (inr c)))
  have hback : ∀ a, back (gluedPart C C' a) = Quot.mk _ a := by
    rintro ((q | c) | (q | c))
    · induction q using Quotient.inductionOn with
      | _ p => exact mk_midRegion_lowPort C C' p
    · rfl
    · induction q using Quotient.inductionOn with
      | _ p => exact mk_midRegion_upPort C C' p
    · rfl
  exact ⟨fun h => congrArg (Quot.lift (gluedPart C C') hresp) h,
    fun h => by rw [← hback a, ← hback b, h]⟩

/-- The glued component of the region at a port of the stack. -/
theorem gluedPart_midRegion (z : Cobordism.Mid O O' O'') :
    gluedPart C C' (midRegion C C' z) = inl (Quotient.mk _ z) := by
  rcases z with i | l | l | l
  exacts [i.elim0, rfl, rfl, rfl]

/-- The region at a port of the glued surface. -/
theorem portRegion_comp (x : Port O O'') :
    portRegion ((seamlessSurface C).comp (seamlessSurface C')) x =
      Quot.mk _ (midRegion C C' (Cobordism.keepPort O' x)) := by
  rcases x with i | l | l
  exacts [i.elim0, rfl, rfl]

/-- Dots and Euler characteristics summed over the regions of one glued component. -/
theorem fiberSum_midRegion {M : Type} [AddCommMonoid M] (z : Cobordism.Mid O O' O'')
    (e : (seamlessSurface C).Region → M) (e' : (seamlessSurface C').Region → M)
    (F : Finset (Port O O') → M) (F' : Finset (Port O' O'') → M)
    (hF : ∀ p, F (C.toCobordism.cls p) = e (inl (Quotient.mk _ p)))
    (hF' : ∀ p, F' (C'.toCobordism.cls p) = e' (inl (Quotient.mk _ p))) :
    fiberSum (Sum.elim e e') (Quot.mk ((seamlessSurface C).RegionJoined (seamlessSurface C')))
        (Quot.mk _ (midRegion C C' z)) =
      (∑ r ∈ (Finset.univ.filter fun p => Cobordism.lowPort O'' p ∈
          C.toCobordism.glueCls C'.toCobordism z).image C.toCobordism.cls, F r) +
        ∑ r ∈ (Finset.univ.filter fun p => Cobordism.upPort O p ∈
          C.toCobordism.glueCls C'.toCobordism z).image C'.toCobordism.cls, F' r := by
  let i₁ : Fintype (seamlessSurface C).Region :=
    (inferInstance : Fintype (Quotient C.rel ⊕ C.closed.ToType))
  let i₂ : Fintype (seamlessSurface C').Region :=
    (inferInstance : Fintype (Quotient C'.rel ⊕ C'.closed.ToType))
  simp only [fiberSum, finsum_eq_sum_of_fintype, mk_eq_mk_iff, gluedPart_midRegion]
  show (∑ a : (Quotient C.rel ⊕ C.closed.ToType) ⊕ (Quotient C'.rel ⊕ C'.closed.ToType),
    if gluedPart C C' a = inl (Quotient.mk _ z) then Sum.elim e e' a else 0) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h₁ : (∑ c : C.closed.ToType, if gluedPart C C' (inl (inr c)) = inl (Quotient.mk _ z)
      then e (inr c) else 0) = 0 := Finset.sum_eq_zero fun c _ => if_neg inr_ne_inl
  have h₂ : (∑ c : C'.closed.ToType, if gluedPart C C' (inr (inr c)) = inl (Quotient.mk _ z)
      then e' (inr c) else 0) = 0 := Finset.sum_eq_zero fun c _ => if_neg inr_ne_inl
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [h₁, h₂, add_zero, add_zero]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (sum_ite_quotient C.toCobordism _ (fun q => e (inl q)) F hF).trans ?_
    refine congrArg (fun s : Finset _ => ∑ r ∈ s.image C.toCobordism.cls, F r)
      (Finset.filter_congr fun p _ => ?_)
    exact ⟨fun h => (C.toCobordism.mem_glueCls C'.toCobordism).2
        ((C.toCobordism.glue C'.toCobordism).symm (Quotient.exact (inl_injective h))),
      fun h => congrArg inl (Quotient.sound
        ((C.toCobordism.glue C'.toCobordism).symm ((C.toCobordism.mem_glueCls C'.toCobordism).1
          h)))⟩
  · refine (sum_ite_quotient C'.toCobordism _ (fun q => e' (inl q)) F' hF').trans ?_
    refine congrArg (fun s : Finset _ => ∑ r ∈ s.image C'.toCobordism.cls, F' r)
      (Finset.filter_congr fun p _ => ?_)
    exact ⟨fun h => (C.toCobordism.mem_glueCls C'.toCobordism).2
        ((C.toCobordism.glue C'.toCobordism).symm (Quotient.exact (inl_injective h))),
      fun h => congrArg inl (Quotient.sound
        ((C.toCobordism.glue C'.toCobordism).symm ((C.toCobordism.mem_glueCls C'.toCobordism).1
          h)))⟩

/-- The Euler characteristic of a region of the glued surface is the weight of the glued
component. -/
theorem euler_comp_midRegion (z : Cobordism.Mid O O' O'') :
    ((seamlessSurface C).comp (seamlessSurface C')).euler (Quot.mk _ (midRegion C C' z)) =
      C.toCobordism.glueWeight C'.toCobordism (C.toCobordism.glueCls C'.toCobordism z) := by
  show glueEuler _ _ _ = _
  unfold glueEuler
  rw [show fiberSum (fun _ => (1 : ℤ)) ((seamlessSurface C).middleRegion (seamlessSurface C'))
      (Quot.mk _ (midRegion C C' z)) = 0 from by
    have : IsEmpty ((circles O').Source × Bool) := inferInstanceAs (IsEmpty (PEmpty × Bool))
    exact finsum_of_isEmpty _, sub_zero]
  refine fiberSum_midRegion C C' z _ _ _ _ (fun p => ?_) fun p => ?_
  · rw [Cobordism.sup_genus_cls]; rfl
  · rw [Cobordism.sup_genus_cls]; rfl

/-- The dots of a region of the glued surface. -/
theorem dots_comp_midRegion (z : Cobordism.Mid O O' O'') :
    ((seamlessSurface C).comp (seamlessSurface C')).dots (Quot.mk _ (midRegion C C' z)) =
      C.glueDots C' (C.toCobordism.glueCls C'.toCobordism z) := by
  refine fiberSum_midRegion C C' z _ _ _ _ (fun p => ?_) fun p => ?_ <;>
  · rw [DottedCobordism.sup_dots_cls]; rfl

/-- A closed component keeps its values in the glued surface. -/
theorem fiberSum_closed {M : Type} [AddCommMonoid M]
    (e : (seamlessSurface C).Region ⊕ (seamlessSurface C').Region → M)
    (c : C.closed.ToType ⊕ C'.closed.ToType) :
    fiberSum e (Quot.mk ((seamlessSurface C).RegionJoined (seamlessSurface C')))
        (Quot.mk _ (Sum.map inr inr c)) = e (Sum.map inr inr c) := by
  let i₁ : Fintype (seamlessSurface C).Region := Fintype.ofFinite _
  let i₂ : Fintype (seamlessSurface C').Region := Fintype.ofFinite _
  simp only [fiberSum, finsum_eq_sum_of_fintype, mk_eq_mk_iff]
  refine (Finset.sum_eq_single _ (fun a _ ha => if_neg fun h => ha ?_) (by simp)).trans (if_pos rfl)
  rcases c with c | c <;> rcases a with (q | a) | (q | a)
  all_goals first
    | exact absurd h inl_ne_inr
    | exact congrArg inl (congrArg inr (inl_injective (inr_injective h)))
    | exact congrArg inr (congrArg inr (inr_injective (inr_injective h)))
    | exact absurd (inr_injective h) inl_ne_inr
    | exact absurd (inr_injective h) inr_ne_inl

/-- The Euler characteristic and the dots of a closed component in the glued surface. -/
theorem values_comp_closed (c : C.closed.ToType ⊕ C'.closed.ToType) :
    (((seamlessSurface C).comp (seamlessSurface C')).euler (Quot.mk _ (Sum.map inr inr c)),
        ((seamlessSurface C).comp (seamlessSurface C')).dots (Quot.mk _ (Sum.map inr inr c))) =
      Sum.elim (fun a => ((2 - 2 * (a.1.1 : ℤ), a.1.2) : ℤ × ℕ))
        (fun a => (2 - 2 * (a.1.1 : ℤ), a.1.2)) c := by
  show (glueEuler _ _ _, fiberSum _ _ _) = _
  unfold glueEuler
  rw [fiberSum_closed, fiberSum_closed,
    show fiberSum (fun _ => (1 : ℤ)) ((seamlessSurface C).middleRegion (seamlessSurface C'))
      (Quot.mk _ (Sum.map inr inr c)) = 0 from by
    have : IsEmpty ((circles O').Source × Bool) := inferInstanceAs (IsEmpty (PEmpty × Bool))
    exact finsum_of_isEmpty _, sub_zero]
  rcases c with a | a <;> rfl

/-- A glued component without ports of the composite has Euler characteristic two less twice its
genus. -/
theorem glueWeight_of_closed (z : Cobordism.Mid O O' O'')
    (hz : ∀ x, Cobordism.keepPort O' x ∉ C.toCobordism.glueCls C'.toCobordism z) :
    C.toCobordism.glueWeight C'.toCobordism (C.toCobordism.glueCls C'.toCobordism z) =
      2 - 2 * (C.toCobordism.glueGenus C'.toCobordism
        (C.toCobordism.glueCls C'.toCobordism z) : ℤ) := by
  have h := C.toCobordism.two_mul_glueGenus C'.toCobordism z
  have h0 : (Finset.univ.filter fun x => Cobordism.keepPort O' x ∈
      C.toCobordism.glueCls C'.toCobordism z) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x _ hx => hz x hx
  rw [h0, show pointCount (C.toCobordism.glueCls C'.toCobordism z) = 0 from
    (by simp [pointCount])] at h
  have hc : circleCount O O'' (∅ : Finset (Port O O'')) = 0 := by simp [circleCount]
  rw [hc] at h
  push_cast at h
  omega

/-- **A cobordism placed atop another gives the glued surface.** -/
theorem isHomeomorphic_seamlessSurface_comp :
    ((seamlessSurface C).comp (seamlessSurface C')).IsHomeomorphic
      (seamlessSurface (C.comp C')) := by
  let Y := (seamlessSurface C).comp (seamlessSurface C')
  let G := C.toCobordism.glueCls C'.toCobordism
  let Ks : Finset (Finset (Cobordism.Mid O O' O'')) :=
    (Finset.univ.image G).filter fun K => ∀ x, Cobordism.keepPort O' x ∉ K
  have hK : ∀ K : Ks, ∃ z, G z = K.1 := fun K => by
    obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (Finset.mem_filter.1 K.2).1
    exact ⟨z, hz⟩
  choose rep hrep using hK
  have hsame : ∀ z w, Quot.mk ((seamlessSurface C).RegionJoined (seamlessSurface C'))
      (midRegion C C' z) = Quot.mk _ (midRegion C C' w) ↔ G z = G w := fun z w => by
    rw [mk_eq_mk_iff, gluedPart_midRegion, gluedPart_midRegion]
    exact ⟨fun h => (C.toCobordism.glueCls_eq_iff C'.toCobordism).2
        (Quotient.exact (inl_injective h)),
      fun h => congrArg inl (Quotient.sound ((C.toCobordism.glueCls_eq_iff C'.toCobordism).1 h))⟩
  have hmixed : ∀ z c, Quot.mk ((seamlessSurface C).RegionJoined (seamlessSurface C'))
      (midRegion C C' z) ≠ Quot.mk _ (Sum.map inr inr c) := fun z c h => by
    rw [mk_eq_mk_iff, gluedPart_midRegion] at h
    rcases c with c | c <;> exact inl_ne_inr h
  let free : (C.closed.ToType ⊕ C'.closed.ToType) ⊕ Ks → Y.Region :=
    Sum.elim (fun c => Quot.mk _ (Sum.map inr inr c)) fun K => Quot.mk _ (midRegion C C' (rep K))
  have : IsEmpty Y.Seam := ⟨Quot.ind fun z => (isEmptyElim z : False)⟩
  refine isHomeomorphic_seamlessSurface _ Y free ?_ (fun a x => ?_) (Quot.ind fun a => ?_)
    (fun x y => ?_) (fun x => ?_) (fun x => ?_) ?_
  · rintro (c | K) (c' | K') h
    · have h' := (mk_eq_mk_iff C C' _ _).1 h
      rcases c with c | c <;> rcases c' with c' | c'
      · exact congrArg (fun a => inl (inl a)) (inl_injective (inr_injective h'))
      · exact absurd (inr_injective h') inl_ne_inr
      · exact absurd (inr_injective h') inr_ne_inl
      · exact congrArg (fun a => inl (inr a)) (inr_injective (inr_injective h'))
    · exact absurd h.symm (hmixed _ _)
    · exact absurd h (hmixed _ _)
    · have h' := (hsame _ _).1 h
      rw [hrep, hrep] at h'
      exact congrArg inr (Subtype.ext h')
  · rw [show portRegion Y x = _ from portRegion_comp C C' x]
    rcases a with c | K
    · exact hmixed _ _
    · intro h
      have h' := (hsame _ _).1 h
      rw [hrep] at h'
      exact (Finset.mem_filter.1 K.2).2 x (h' ▸ (C.toCobordism.mem_glueCls C'.toCobordism).2
        ((C.toCobordism.glue C'.toCobordism).refl _))
  · rcases hg : gluedPart C C' a with q | c
    · induction q using Quotient.inductionOn with
      | _ z =>
        have ha : Quot.mk ((seamlessSurface C).RegionJoined (seamlessSurface C')) a =
            Quot.mk _ (midRegion C C' z) :=
          (mk_eq_mk_iff C C' _ _).2 (by rw [hg, gluedPart_midRegion])
        rw [ha]
        by_cases h : ∀ x, Cobordism.keepPort O' x ∉ G z
        · refine .inr ⟨inr ⟨G z, Finset.mem_filter.2
            ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h⟩⟩, ?_⟩
          exact (hsame _ _).2 (hrep _)
        · obtain ⟨x, hx⟩ := not_forall.1 h
          refine .inl ⟨x, (portRegion_comp C C' x).trans ((hsame _ _).2 ?_)⟩
          exact ((C.toCobordism.glueCls_eq_iff C'.toCobordism).2
            ((C.toCobordism.mem_glueCls C'.toCobordism).1 (not_not.1 hx))).symm
    · refine .inr ⟨inl c, (mk_eq_mk_iff C C' _ _).2 ?_⟩
      rw [hg]
      rcases c with c | c <;> rfl
  · rw [show portRegion Y x = _ from portRegion_comp C C' x,
      show portRegion Y y = _ from portRegion_comp C C' y]
    exact (hsame _ _).trans (C.toCobordism.glueCls_eq_iff C'.toCobordism)
  · rw [show portRegion Y x = _ from portRegion_comp C C' x, euler_comp_midRegion]
    refine ((C.toCobordism.weight_comp C'.toCobordism x).symm.trans ?_)
    unfold Cobordism.weight
    rfl
  · rw [show portRegion Y x = _ from portRegion_comp C C' x, dots_comp_midRegion]
    rfl
  · show _ = Multiset.map _ (C.closed + C'.closed + Ks.val.map _)
    rw [Multiset.map_add, Multiset.map_add, ← Finset.univ_disjSum_univ, Finset.val_disjSum,
      Multiset.map_disjSum, ← Finset.univ_disjSum_univ, Finset.val_disjSum,
      Multiset.map_disjSum]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact (Multiset.map_congr rfl fun c _ => values_comp_closed C C' (inl c)).trans
        (Multiset.map_univ (m := C.closed) fun a => (2 - 2 * (a.1 : ℤ), a.2))
    · exact (Multiset.map_congr rfl fun c _ => values_comp_closed C C' (inr c)).trans
        (Multiset.map_univ (m := C'.closed) fun a => (2 - 2 * (a.1 : ℤ), a.2))
    · rw [Multiset.map_map, Finset.univ_eq_attach]
      refine (Multiset.map_congr rfl fun K _ => ?_).trans (Multiset.attach_map_val' Ks.val _)
      show ((((seamlessSurface C).comp (seamlessSurface C')).euler
          (Quot.mk _ (midRegion C C' (rep K)))),
          ((seamlessSurface C).comp (seamlessSurface C')).dots
            (Quot.mk _ (midRegion C C' (rep K)))) =
        (2 - 2 * (C.toCobordism.glueGenus C'.toCobordism K.1 : ℤ), C.glueDots C' K.1)
      rw [euler_comp_midRegion, dots_comp_midRegion, glueWeight_of_closed C C' _ (by
        rw [show C.toCobordism.glueCls C'.toCobordism (rep K) = K.1 from hrep K]
        exact (Finset.mem_filter.1 K.2).2),
        show C.toCobordism.glueCls C'.toCobordism (rep K) = K.1 from hrep K]

end comp

end Export.LinkHom

end
