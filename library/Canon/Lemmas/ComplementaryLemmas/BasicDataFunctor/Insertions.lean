/-
What the moves do to the pieces of a glued surface.
-/
import Canon.Lemmas.ComplementaryLemmas.BasicDataFunctor.Circles

/-!
# The moves of a glued surface and its pieces

The moves F, S, A and D replace some pieces of a glued surface by others: they carry the union of
the old pieces onto that of the new ones, and the other pieces stay.

## Main results

* `ComplementaryLemmas.BasicDataFunctor.collar_param`, `cap_param`: the circles under the moves A and D.
* `ComplementaryLemmas.BasicDataFunctor.carriesOnto_of_isFMoveOn`, `carriesOnto_of_isSMoveOn`,
  `carriesOnto_of_isCollarOn`, `carriesOnto_of_isCapOn`: the moves carry old pieces onto new ones.
-/

open ExtendedSurface ModularFunctor ModularFunctor.LabelSet ModularFunctor.Reconstruction

noncomputable section

namespace ComplementaryLemmas.BasicDataFunctor

variable {L : Type} [ModularFunctor.LabelSet L]

/-- A surface glued from two surfaces is the union of their images. -/
theorem incl_surjective {Y₁ Y₂ : ExtendedSurface} {i₁ : Y₁.boundaryIndex} {i₂ : Y₂.boundaryIndex}
    {l : Y₁.boundaryIndex ⊕ Y₂.boundaryIndex → L} (G : PairGluing Y₁ Y₂ i₁ i₂ l) :
    Function.Surjective G.incl := fun z => by
  obtain ⟨y, hy⟩ := Quot.exists_rep (G.equiv z)
  refine ⟨G.split y, ?_⟩
  rw [PairGluing.incl, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_eq]
  exact hy

/-- The circles of the two surfaces, in the surface glued from them. -/
theorem incl_param {Y₁ Y₂ : ExtendedSurface} {i₁ : Y₁.boundaryIndex} {i₂ : Y₂.boundaryIndex}
    {l : Y₁.boundaryIndex ⊕ Y₂.boundaryIndex → L} (G : PairGluing Y₁ Y₂ i₁ i₂ l)
    (i : Y₁.boundaryIndex ⊕ Y₂.boundaryIndex) (t : stdPLCircle) :
    G.incl (i.map (Y₁.param · t) (Y₂.param · t)) =
      G.equiv.symm (G.surface.gluingMap _ (G.surface.param (G.circle i) t)) := by
  rw [PairGluing.incl, ← G.split_param, Homeomorph.symm_apply_apply]

/-- The collar moves the circle at which the annulus is glued to the free circle of the annulus, and
no other circle. -/
theorem collar_param {Y : LabeledExtendedSurface L} {i : Y.toExtendedSurface.boundaryIndex}
    {A : StandardSurface 2} {σ : A.Seams} (C : AnnulusCollar Y i A σ)
    {k : Homeo Y.toExtendedSurface C.gluing.glued.toExtendedSurface}
    (hk : (Quot.mk _ k : MappingClass _ _) = C.inclusion.toExtendedMorphism.mappingClass) :
    (∀ t, k.toHomeomorph (Y.toExtendedSurface.param i t) =
      C.gluing.incl (.inr (A.param (A.numbering 0) t))) ∧ ∀ j, j ≠ i → ∀ t,
      k.toHomeomorph (Y.toExtendedSurface.param j t) =
        C.gluing.incl (.inl (Y.toExtendedSurface.param j t)) := by
  obtain ⟨h, -, hh, hp, -⟩ := C.isotopy
  have key : ∀ j t, k.toHomeomorph (Y.toExtendedSurface.param j t) = _ := fun j t =>
    ((eq_on_param (hk.trans hh.symm) j t).trans (C.gluing.equiv.eq_symm_apply.2 (hp j t))).trans
      (incl_param C.gluing _ t).symm
  exact ⟨fun t => (key i t).trans (by rw [if_pos rfl]; rfl),
    fun j hj t => (key j t).trans (by rw [if_neg hj]; rfl)⟩

/-- The capped pair of pants becomes an annulus, and its two free circles those of the annulus. -/
theorem cap_param {P : StandardSurface 3} {D : StandardSurface 1} {A : StandardSurface 2} {a : L}
    (C : CapData P D A a)
    {k : Homeo C.gluing.glued.toExtendedSurface (A.labeled ![a, dual a]).toExtendedSurface}
    (hk : (Quot.mk _ k : MappingClass _ _) = C.move.toExtendedMorphism.mappingClass) (j : Fin 2)
    (t : stdPLCircle) : k.toHomeomorph (C.gluing.incl (.inl (P.param (P.numbering j.castSucc) t))) =
      A.param (A.numbering j) t := by
  obtain ⟨h, hh, hp⟩ := C.map_param
  obtain ⟨i, hi⟩ := C.gluing.exists_param_eq (.inl (P.numbering j.castSucc))
    (fun h => (by decide : ∀ j : Fin 2, j.castSucc ≠ 2) j (P.numbering.injective (Sum.inl.inj h)))
    Sum.inl_ne_inr
  have key : C.gluing.incl (.inl (P.param (P.numbering j.castSucc) t)) =
      C.gluing.glued.toExtendedSurface.param i t :=
    (incl_param C.gluing (.inl _) t).trans (C.gluing.equiv.eq_symm_apply.2 (hi t)).symm
  rw [← hp, key, eq_on_param (hk.trans hh.symm)]

section Pieces

variable {S : ∀ t : Fin 3, StandardSurface ((t : ℕ) + 1)} {n n' : Fin 3 → ℕ}
  {W W' : ExtendedSurface} {Qn : QSurface S n} {Qn' : QSurface S n'} (p : QGluing Qn W)
  (p' : QGluing Qn' W') {T : Set (QIndex n)} {T' : Set (QIndex n')} {ρ : QReordering n' T}
  {h : W.carrier ≃ₜ W'.carrier}

/-- The homeomorphism `h` carries the union of the pieces `T` onto that of the pieces `T'`. -/
def CarriesOnto (T : Set (QIndex n)) (T' : Set (QIndex n')) (h : W.carrier ≃ₜ W'.carrier) : Prop :=
  (∀ c ∈ T, ∀ x, ∃ c' ∈ T', ∃ x', h (p.piece c x) = p'.piece c' x') ∧
    ∀ c' ∈ T', ∀ x', ∃ c ∈ T, ∃ x, h (p.piece c x) = p'.piece c' x'

variable {p p'}

/-- No piece off `T` is carried to one in `T'`. -/
theorem reordering_notMem (hρ : p.IsIdOff p' T ρ h) (hT : CarriesOnto p p' T T' h)
    (c : {c // c ∉ T}) : (⟨c.1.1, ρ c⟩ : QIndex n') ∉ T' := fun hc => by
  obtain ⟨x, hx⟩ := exists_interior (S c.1.1)
  obtain ⟨c₁, hc₁, x₁, h₁⟩ := hT.2 _ hc x
  have h₂ := piece_eq p (h.injective ((hρ.2 c x).trans h₁.symm)) hx
  obtain rfl : c₁ = c.1 := (congrArg Sigma.fst h₂).symm
  exact c.2 hc₁

open scoped Classical in
/-- The product over the pieces off `T` is that over the pieces off `T'`. -/
theorem prod_eq_of_isIdOff (hρ : p.IsIdOff p' T ρ h) (hT : CarriesOnto p p' T T' h)
    {f : QIndex n → ℂ} {g : QIndex n' → ℂ} (hfg : ∀ c, g ⟨c.1.1, ρ c⟩ = f c.1) :
    ∏ c with c ∉ T, f c = ∏ c' with c' ∉ T', g c' := by
  have key (c) (hc : c ∈ Finset.univ.filter (· ∉ T)) : c ∉ T := (Finset.mem_filter.1 hc).2
  refine Finset.prod_bij (fun c hc => ⟨c.1, ρ ⟨c, key c hc⟩⟩) (fun c hc => ?_)
    (fun c hc c' hc' h => ?_) (fun c' hc' => ?_) fun c hc => (hfg ⟨c, key c hc⟩).symm
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, reordering_notMem hρ hT ⟨c, key c hc⟩⟩
  · exact congrArg Subtype.val (@hρ.1 ⟨c, key c hc⟩ ⟨c', key c' hc'⟩ h)
  · obtain ⟨c, hc⟩ := exists_reordering_eq _ _ hρ hT.1 c' (Finset.mem_filter.1 hc').2
    exact ⟨c.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, c.2⟩, hc⟩

/-- The move S carries the moved piece onto the new one. -/
theorem carriesOnto_of_isSMoveOn {c : QIndex n} {c' : Fin (n' c.1)} {i j : Fin (c.1 + 1)}
    (hS : p.IsSMoveOn L p' c c' i j h) : CarriesOnto p p' {c} {⟨c.1, c'⟩} h := by
  obtain ⟨-, -, M, k, -, hk⟩ := hS
  have hs := M.equiv.symm.surjective.comp Quot.mk_surjective
  constructor
  · rintro c₁ hc x
    obtain rfl := (hc : c₁ = c).symm
    obtain ⟨y, hy⟩ := hs (k.toHomeomorph (M.equiv.symm ((S c.1).gluingMap _ x)))
    exact ⟨_, rfl, y, hk x y hy.symm⟩
  · rintro _ rfl y
    obtain ⟨x, hx⟩ := hs (k.toHomeomorph.symm (M.equiv.symm ((S c.1).gluingMap _ y)))
    exact ⟨_, rfl, x, hk x y (k.toHomeomorph.eq_symm_apply.1 hx)⟩

/-- The move F carries the two moved pieces onto the two new ones. -/
theorem carriesOnto_of_isFMoveOn {a b : Fin (n 2)} {a' b' : Fin (n' 2)}
    (hF : p.IsFMoveOn L p' a b a' b' h) :
    CarriesOnto p p' {⟨2, a⟩, ⟨2, b⟩} {⟨2, a'⟩, ⟨2, b'⟩} h := by
  obtain ⟨-, -, -, F, k, -, hk⟩ := hF
  have h₁ : ∀ y, ∃ c' ∈ ({⟨2, a'⟩, ⟨2, b'⟩} : Set (QIndex n')), ∃ x',
      h (Sum.elim (p.piece ⟨2, a⟩) (p.piece ⟨2, b⟩) y) = p'.piece c' x' := fun y => by
    obtain ⟨z, hz⟩ := incl_surjective F.target (k.toHomeomorph (F.source.incl y))
    have := hk y z hz.symm
    rcases z with z | z
    exacts [⟨_, .inl rfl, z, this⟩, ⟨_, .inr rfl, z, this⟩]
  have h₂ : ∀ z, ∃ c ∈ ({⟨2, a⟩, ⟨2, b⟩} : Set (QIndex n)), ∃ x,
      h (p.piece c x) = Sum.elim (p'.piece ⟨2, a'⟩) (p'.piece ⟨2, b'⟩) z := fun z => by
    obtain ⟨y, hy⟩ := incl_surjective F.source (k.toHomeomorph.symm (F.target.incl z))
    have := hk y z (k.toHomeomorph.eq_symm_apply.1 hy)
    rcases y with y | y
    exacts [⟨_, .inl rfl, y, this⟩, ⟨_, .inr rfl, y, this⟩]
  constructor
  · rintro _ (rfl | rfl) x
    exacts [h₁ (.inl x), h₁ (.inr x)]
  · rintro _ (rfl | rfl) x
    exacts [h₂ (.inl x), h₂ (.inr x)]

/-- The collar carries a piece onto the new piece and the new annulus. -/
theorem carriesOnto_of_isCollarOn {c : QIndex n} {j : Fin (c.1 + 1)} {c' : Fin (n' c.1)}
    {a : Fin (n' 1)} (hc : p.IsCollarOn L p' c j c' a h) :
    CarriesOnto p p' {c} {⟨c.1, c'⟩, ⟨1, a⟩} h := by
  obtain ⟨-, σ, C, k, -, hk⟩ := hc
  have h₂ : ∀ z, ∃ c₁ ∈ ({c} : Set (QIndex n)), ∃ x,
      h (p.piece c₁ x) = Sum.elim (p'.piece ⟨c.1, c'⟩) (p'.piece ⟨1, a⟩) z := fun z =>
    ⟨c, rfl, k.toHomeomorph.symm (C.gluing.incl z),
      hk _ z (Homeomorph.apply_symm_apply _ _)⟩
  constructor
  · rintro _ rfl x
    obtain ⟨z, hz⟩ := incl_surjective C.gluing (k.toHomeomorph x)
    have := hk x z hz.symm
    rcases z with z | z
    exacts [⟨_, .inl rfl, z, this⟩, ⟨_, .inr rfl, z, this⟩]
  · rintro _ (rfl | rfl) x
    exacts [h₂ (.inl x), h₂ (.inr x)]

/-- An annulus is carried onto the pair of pants and the disc that replace it. -/
theorem carriesOnto_of_isCapOn {a : Fin (n 1)} {b : Fin (n' 2)} {d : Fin (n' 0)}
    (hc : p.IsCapOn L p' a b d h) : CarriesOnto p p' {⟨1, a⟩} {⟨2, b⟩, ⟨0, d⟩} h := by
  obtain ⟨-, C, k, -, hk⟩ := hc
  have h₂ : ∀ z, ∃ c₁ ∈ ({⟨1, a⟩} : Set (QIndex n)), ∃ x,
      h (p.piece c₁ x) = Sum.elim (p'.piece ⟨2, b⟩) (p'.piece ⟨0, d⟩) z := fun z =>
    ⟨_, rfl, _, hk z⟩
  constructor
  · rintro _ rfl x
    obtain ⟨z, hz⟩ := incl_surjective C.gluing (k.toHomeomorph.symm x)
    have hx : k.toHomeomorph (C.gluing.incl z) = x := k.toHomeomorph.eq_symm_apply.1 hz
    have := hk z
    rw [hx] at this
    rcases z with z | z
    exacts [⟨_, .inl rfl, z, this⟩, ⟨_, .inr rfl, z, this⟩]
  · rintro _ (rfl | rfl) x
    exacts [h₂ (.inl x), h₂ (.inr x)]

end Pieces

end ComplementaryLemmas.BasicDataFunctor
